"""Keep the public index in sync with the Lean certificates and their log."""
import csv
from pathlib import Path
import unittest


OEIS = Path(__file__).resolve().parents[1] / "oeis"


class CatalogTests(unittest.TestCase):
    def test_certificates_and_declarations(self):
        with (OEIS / "catalogo.csv").open(encoding="utf-8", newline="") as source:
            rows = list(csv.DictReader(source))
        log = (OEIS / "verificacion/lean.txt").read_text(encoding="utf-8")
        self.assertEqual({OEIS / row["archivo_lean"] for row in rows}, set(OEIS.rglob("*.lean")))
        for row in rows:
            with self.subTest(result=row["resultado"]):
                path = row["archivo_lean"]
                block = log.split(f"\noeis/{path}\n", 1)[1].split("\n\n", 1)[0]
                self.assertIn(f"'{row['teorema']}' ", block)
                self.assertTrue((OEIS / row["ficha"].split("#")[0]).is_file())
