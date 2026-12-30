import subprocess
import sys

lines = open("tcb/manifest.txt", encoding="utf-8").read().splitlines()
assert len(lines) > 0

for line in lines:
    words = line.split()
    expected_code = int(words[0])
    command = [sys.executable, "-B"] + words[1:]
    actual_code = subprocess.run(command).returncode
    if actual_code != expected_code:
        sys.exit("failed: " + line)
