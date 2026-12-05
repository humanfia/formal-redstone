"""Run the repository's 26.3 recorder on Windows or Unix, in a fresh local world."""

import hashlib
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import urllib.request
import zipfile


VERSION = "26.3"
SHA1 = "33680f5f2ac32864d6d7cf5e56a705fdb3e05f4c"
URL = f"https://piston-data.mojang.com/v1/objects/{SHA1}/server.jar"
HARNESS = Path(__file__).resolve().parents[1] / "harness"


def default_cache():
    if "MC_HOME" in os.environ:
        return Path(os.environ["MC_HOME"])
    base = os.environ.get("LOCALAPPDATA") or os.environ.get("XDG_CACHE_HOME") or Path.home() / ".cache"
    return Path(base) / "redstone-formalization" / f"mc-{VERSION}"


def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha1").hexdigest()


def publish_directory(source, target):
    try:
        source.rename(target)
    except OSError:
        if not target.is_dir():  # A simultaneous invocation can publish the same build first.
            raise


def prepare(cache):
    cache.mkdir(parents=True, exist_ok=True)
    bundle = cache / "server.jar"
    libraries = cache / ("door-libs-" + SHA1)
    with tempfile.TemporaryDirectory(dir=cache) as temp:
        stage = Path(temp)
        if not bundle.is_file():
            print(f"Downloading Minecraft Java {VERSION}", file=sys.stderr)
            part = stage / "server.jar"
            with urllib.request.urlopen(URL, timeout=120) as src, part.open("wb") as dst:
                shutil.copyfileobj(src, dst)
            if digest(part) != SHA1:
                raise ValueError("the downloaded server.jar failed its Mojang SHA-1 check")
            part.replace(bundle)
        if digest(bundle) != SHA1:
            raise ValueError(f"expected the official {VERSION} server ({SHA1}) at {bundle}")
        if not libraries.is_dir():
            jars = stage / "jars"
            jars.mkdir()
            with zipfile.ZipFile(bundle) as archive:
                for info in archive.infolist():
                    if info.filename.startswith(("META-INF/versions/", "META-INF/libraries/")) and info.filename.endswith(".jar"):
                        archive.extract(info, jars)
            publish_directory(jars, libraries)

        sources = sorted((HARNESS / "src").rglob("*.java"))
        key = hashlib.sha256(SHA1.encode())
        for source in sources:
            key.update(source.read_bytes())
        build = cache / ("door-harness-" + key.hexdigest()[:20])
        classpath = os.pathsep.join(str(p) for p in sorted(libraries.rglob("*.jar")))
        if not build.is_dir():
            classes = stage / "build" / "classes"
            classes.mkdir(parents=True)
            subprocess.run(["javac", "-encoding", "UTF-8", "-proc:none", "-d", str(classes),
                            "-cp", classpath, *map(str, sources)], check=True, stdout=sys.stderr)
            manifest = stage / "manifest"
            manifest.write_text("Premain-Class: rsharness.PatchRandomSupport\n", encoding="ascii")
            subprocess.run(["jar", "--create", "--file", str(classes.parent / "agent.jar"),
                            "--manifest", str(manifest), "-C", str(classes),
                            "rsharness/PatchRandomSupport.class"], check=True, stdout=sys.stderr)
            publish_directory(classes.parent, build)
    return build / "agent.jar", str(build / "classes") + os.pathsep + classpath


def record(runtime, jobs, parent):
    agent, classpath = runtime
    with tempfile.TemporaryDirectory(dir=parent) as temp:
        world = Path(temp)
        # Same world and EULA settings as tools/harness/run.sh.
        (world / "eula.txt").write_text("eula=true\n", encoding="ascii")
        shutil.copyfile(HARNESS / "server.properties", world / "server.properties")
        job_file = world / "jobs.tsv"
        job_file.write_text("".join(f"{s.resolve()}\t{t.resolve()}\n" for s, t in jobs), encoding="utf-8")
        with (world / "server.log").open("w+b") as log:
            result = subprocess.run(["java", "-Xmx2500m", "-XX:ActiveProcessorCount=2",
                                     "-Djava.awt.headless=true", "-Dfile.encoding=UTF-8",
                                     f"-javaagent:{agent}=door", "-cp", classpath, "rsharness.Main",
                                     "record", str(job_file)], cwd=world, stdin=subprocess.DEVNULL,
                                    stdout=log, stderr=log)
            log.seek(0)
            output = log.read().decode("utf-8", errors="replace")
        if result.returncode not in (0, 1):
            raise RuntimeError("\n".join(output.splitlines()[-18:]))
        errors = {}
        for scenario, path in jobs:
            failures = [s for s in output.splitlines() if f"FAILED {scenario.resolve()}:" in s]
            name = scenario.name.removesuffix(".scenario.json")
            failures += [s for s in output.splitlines() if f"harness: ok {name} (" in s and "WARNING:" in s]
            if failures:
                errors[scenario] = "\n".join(failures)
            elif not path.exists():
                raise RuntimeError(f"the recorder produced no trace for {scenario.name}\n" + output[-1500:])
        if result.returncode and not errors:
            raise RuntimeError(output[-1500:])
        return errors
