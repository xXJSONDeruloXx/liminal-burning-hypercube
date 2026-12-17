"""Build the project and check the axiom reports emitted by Lean 4.24."""
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parent
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
REQUIRED = {"Liminal.Game.uniform_asymptotic", "Liminal.Game.limit_of_rate"}


def main():
    audit = (ROOT / "Audit.lean").read_text(encoding="utf-8")
    names = set(re.findall(r"^#print axioms (\S+)$", audit, re.MULTILINE))
    if not REQUIRED <= names:
        raise SystemExit(f"Missing audit targets {REQUIRED - names}")
    subprocess.run(["lake", "build"], cwd=ROOT, check=True)
    result = subprocess.run(
        ["lake", "env", "lean", "Audit.lean"], cwd=ROOT, text=True,
        stdout=subprocess.PIPE, stderr=subprocess.STDOUT
    )
    print(result.stdout, end="")
    result.check_returncode()
    reports = re.findall(
        r"^'([^']+)' depends on axioms:\s*\[([^\]]*)\]", result.stdout, re.MULTILINE
    )
    seen = set()
    for name, raw in reports:
        seen.add(name)
        extra = {x.strip() for x in raw.split(",") if x.strip()} - ALLOWED
        if extra:
            raise SystemExit(f"Unexpected axioms for {name} {sorted(extra)}")
    if names != seen:
        raise SystemExit(f"Incomplete or unexpected audit output {sorted(names ^ seen)}")
    print(f"Verified axiom reports for {len(seen)} declarations.")


if __name__ == "__main__":
    main()
