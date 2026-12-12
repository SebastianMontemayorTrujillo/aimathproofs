"""Exercise certificate discovery and failures without installing Lean or mathlib."""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest


SCRIPT = Path(__file__).resolve().parents[1] / "oeis" / "verificar-lean.sh"


class VerificationTests(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        self.proofs = self.root / "oeis"
        self.proofs.mkdir()
        self.script = shutil.copy2(SCRIPT, self.proofs)
        self.command("lake", '[[ $1 == env ]] || exit 2\nshift\nexec "$@"')
        self.command("lean", """
            if [[ $1 == --version ]]; then exit 0; fi
            [[ $1 == -j && $2 == 1 && $3 == --error=warning ]] || exit 3
            printf '%s\\0' "$4" >> checked
            [[ -f $4 && $4 != *bad.lean ]]
        """)

    def command(self, name, body):
        path = self.root / name
        path.write_text("#!/usr/bin/env bash\n" + body + "\n")
        path.chmod(0o755)

    def verify(self):
        env = dict(os.environ, PATH=f"{self.root}{os.pathsep}{os.environ['PATH']}")
        return subprocess.run(["bash", self.script], env=env, cwd=self.proofs,
                              capture_output=True, text=True)

    def test_empty_tree_fails(self):
        self.assertNotEqual(self.verify().returncode, 0)

    def test_partial_discovery_fails(self):
        (self.proofs / "ok.lean").touch()
        self.command("find", r"printf 'oeis/ok.lean\0'; exit 1")
        self.assertNotEqual(self.verify().returncode, 0)

    def test_sorted_paths_and_unusual_names(self):
        (self.proofs / "Z.lean").touch()
        folder = self.proofs / "A folder"
        folder.mkdir()
        (folder / "two\nlines.lean").touch()
        (folder / "ignore.txt").touch()
        result = self.verify()
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual((self.root / "checked").read_bytes(),
                         b"oeis/A folder/two\nlines.lean\0oeis/Z.lean\0")

    def test_stops_at_first_failed_certificate(self):
        for name in ("bad.lean", "next.lean"):
            (self.proofs / name).touch()
        self.assertNotEqual(self.verify().returncode, 0)
        self.assertEqual((self.root / "checked").read_bytes(), b"oeis/bad.lean\0")
