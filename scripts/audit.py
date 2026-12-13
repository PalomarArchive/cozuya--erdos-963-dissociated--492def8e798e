"""Check dependency revisions, Lean source layout, and the theorem axiom allowlist."""

import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys


def git_revision(path):
    return subprocess.check_output(
        ["git", "-C", path, "rev-parse", "HEAD"], text=True
    ).strip()


def check_pins():
    pins = json.loads(Path("TOOLCHAIN.json").read_text())
    lock = json.loads(Path("lake-manifest.json").read_text())
    lean_revision = subprocess.check_output(["lean", "--githash"], text=True).strip()
    if lean_revision != pins["lean_commit"]:
        raise SystemExit(f"Unexpected Lean revision: {lean_revision}")
    for package in lock["packages"]:
        name = package["name"]
        expected = package["rev"]
        actual = git_revision(f"{lock['packagesDir']}/{name}")
        if actual != expected:
            raise SystemExit(f"{name}: expected {expected}, got {actual}")
        if name == "mathlib" and actual != pins["mathlib_commit"]:
            raise SystemExit(f"Unexpected Mathlib revision: {actual}")
        print(f"{name} {actual}")


def check_axioms(log):
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    commands = Path("scripts/PrintAxioms.lean").read_text()
    expected = re.findall(r"^#print axioms (\S+)$", commands, re.MULTILINE)
    actual = {}
    for line in Path(log).read_text().splitlines():
        match = re.fullmatch(
            r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",
            line,
        )
        if match is None:
            raise SystemExit(f"Unexpected axiom audit output: {line}")
        name, dependencies = match.groups()
        if name in actual:
            raise SystemExit(f"Duplicate axiom audit result for {name}")
        actual[name] = set(dependencies.split(", ")) if dependencies else set()
        extra = actual[name] - allowed
        if extra:
            raise SystemExit(f"{name}: disallowed axioms {', '.join(sorted(extra))}")
    if not expected or list(actual) != expected:
        raise SystemExit("Missing, extra, or misordered axiom results")
    print(f"AXIOM_AUDIT=PASS ({len(actual)} declarations)")


def has_module_header(text):
    """True if the first token after whitespace and plain comments is `module`."""
    index = 0
    while index < len(text):
        if text[index] in " \r\n":
            index += 1
        elif text.startswith("--", index):
            end = text.find("\n", index)
            index = len(text) if end < 0 else end + 1
        elif text.startswith("/-", index) and not text.startswith(("/--", "/-!"), index):
            index += 3
            depth = 1
            while depth:
                marker = re.compile(r"/-|-/").search(text, index)
                if marker is None:
                    return False
                depth += 1 if marker.group() == "/-" else -1
                index = marker.end()
        else:
            return re.match(r"module(?![\w.'!?])", text[index:]) is not None
    return False


def check_sources():
    """Every Lean file is a module of at most 10,000 lines; Challenge.lean stays small."""
    if Path(".git").exists():
        files = subprocess.check_output(
            ["git", "ls-files", "-z", "--cached", "--others", "--exclude-standard", "--", "*.lean"],
            text=True,
        ).split("\0")
        files = sorted(name for name in files if name)
    else:
        # Release archives lack Git metadata. Skip generated trees from .gitignore.
        files = []
        for root, dirs, names in os.walk("."):
            if root == ".":
                dirs[:] = [d for d in dirs if d not in {".lake", ".tools", ".build"}]
            files.extend(str(Path(root) / name) for name in names if name.endswith(".lean"))
        files.sort()
    problems = []
    for name in files:
        path = Path(name)
        if path.is_symlink():
            problems.append(f"{name}: symbolic link")
            continue
        text = path.read_bytes().decode("utf-8")
        lines = text.count("\n") + int(bool(text) and not text.endswith("\n"))
        if path.name != "lakefile.lean" and not has_module_header(text):
            problems.append(f"{name}: no module header")
        if lines > 10_000:
            problems.append(f"{name}: more than 10,000 lines")
        if name == "Challenge.lean" and (lines > 1_000 or len(text.encode()) > 100 * 1024):
            problems.append(f"{name}: over 1,000 lines or 100 KiB")
    for name in ("Challenge.lean", "Solution.lean"):
        if name not in files:
            problems.append(f"{name}: missing")
    if problems:
        raise SystemExit("\n".join(problems))
    print(f"SOURCE_LAYOUT=PASS ({len(files)} Lean modules)")


def record(exit_code, started, finished):
    source_manifest = Path("SOURCE_SHA256SUMS")
    metadata = {
        "verification_exit_code": exit_code,
        "status": "PASS" if exit_code == 0 else "FAIL",
        "started_utc": started,
        "finished_utc": finished,
        "toolchain": json.loads(Path("TOOLCHAIN.json").read_text()),
        "source_manifest_sha256": hashlib.sha256(source_manifest.read_bytes()).hexdigest(),
        "axiom_allowlist": ["propext", "Classical.choice", "Quot.sound"],
    }
    Path(".build/verification.json").write_text(json.dumps(metadata, indent=2) + "\n")


if sys.argv[1:] == ["pins"]:
    check_pins()
elif sys.argv[1:] == ["sources"]:
    check_sources()
elif len(sys.argv) == 3 and sys.argv[1] == "axioms":
    check_axioms(sys.argv[2])
elif len(sys.argv) == 5 and sys.argv[1] == "record":
    record(int(sys.argv[2]), sys.argv[3], sys.argv[4])
else:
    raise SystemExit(
        "Usage: audit.py pins | audit.py sources | audit.py axioms LOG | audit.py record CODE START END"
    )
