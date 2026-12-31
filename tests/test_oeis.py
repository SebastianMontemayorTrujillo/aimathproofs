"""Compare independent computations with the published OEIS results."""
from pathlib import Path
import subprocess
import sys
import unittest


ROOT = Path(__file__).resolve().parents[1]
TRANSCRIPT = ROOT / "oeis" / "verificacion" / "calculos.txt"


class OEISChecks(unittest.TestCase):
    def check_script(self, path):
        # Run only scripts listed in these tests, never commands read from the log.
        command = f"$ python3 oeis/{path}\n"
        transcript = TRANSCRIPT.read_text(encoding="utf-8")
        self.assertEqual(transcript.count(command), 1, command)
        expected = transcript.split(command, 1)[1].split("\n\n", 1)[0]

        # -I keeps PYTHONOPTIMIZE from silently disabling the witness assertions.
        result = subprocess.run(
            [sys.executable, "-I", f"oeis/{path}"], cwd=ROOT,
            capture_output=True, text=True, timeout=120,
        )
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(result.stdout.rstrip("\n"), expected.rstrip("\n"))

    def test_a090287_decimal_period(self):
        self.check_script("contraejemplos/decimal/verify.py")

    def test_a373183_permutations(self):
        self.check_script("contraejemplos/binario/c5.py")

    def test_a262945_and_a270594_representations(self):
        self.check_script("contraejemplos/representaciones/verify_hits.py")

    def test_a155005_witnesses(self):
        self.check_script("A155005/check_witnesses.py")

    def test_a275972_five_parts(self):
        self.check_script("A275972/verify_five.py")

    def test_a277223_multipliers(self):
        self.check_script("A277223/verify.py")

    def test_a381927_lcm(self):
        self.check_script("contraejemplos/divisores/A381927/verify_lcm.py")

    def test_a381927_valuations(self):
        self.check_script("contraejemplos/divisores/A381927/verify_valuations.py")


if __name__ == "__main__":
    unittest.main()
