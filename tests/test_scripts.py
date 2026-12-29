"""Tests of the scripts that need neither the network nor the cache: python3 -m unittest discover tests"""
import base64
import contextlib
import io
import json
import os
import sys
import tempfile
import unittest
import zipfile
from pathlib import Path
from unittest import mock

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))
import article  # noqa: E402
import audit  # noqa: E402
import check_quotes  # noqa: E402
import citations  # noqa: E402
import fetch_texts  # noqa: E402
import normattiva  # noqa: E402


class Normattiva(unittest.TestCase):
    def test_base64_members_are_decoded(self):
        raw = json.dumps({"a": 1}).encode()
        self.assertEqual(normattiva.decode(raw), {"a": 1})
        self.assertEqual(normattiva.decode(base64.b64encode(raw)), {"a": 1})

    def test_open_end_of_validity(self):
        self.assertEqual(normattiva.day("99999999"), "")
        self.assertEqual(normattiva.day("2020-11-05"), "2020-11-05")

    def test_article_labels(self):
        self.assertTrue(article.matches("CODICE CIVILE-art. 2", "2"))
        self.assertFalse(article.matches("CODICE CIVILE-art. 12", "2"))
        self.assertTrue(article.matches("2 bis", "2-bis"))
        self.assertFalse(article.matches("2 bis", "2"))

    def test_parts_of_an_article_of_a_budget_law(self):
        self.assertTrue(article.matches("1 (commi 401-500)", "1/401-500"))
        self.assertFalse(article.matches("1 (commi 401-500)", "1"))


class Quotes(unittest.TestCase):
    def test_marks_and_notes_are_left_out(self):
        self.assertEqual(check_quotes.normal("e' di ((duecento)), ((quattro)) ((20))"), "e' di duecento, quattro 20")
        self.assertEqual(check_quotes.normal("successivo. (129a) (348) Allo"), "successivo. Allo")

    def test_tags(self):
        self.assertEqual(check_quotes.TAG.search("[RD:1942:262 art. 1, 2-bis]").groups(), ("RD:1942:262", "1, 2-bis"))
        self.assertTrue(check_quotes.TAG.search("[COST:0:0 art. 77]"))


class Citations(unittest.TestCase):
    def cite(self, text):
        m = citations.CITE.search(text)
        kind = next(citations.KINDS[i][1] for i in range(len(citations.KINDS)) if m[f"k{i}"])
        return kind, m["d"], m["m"], m["y"], m["n"]

    def test_kinds_are_kept_apart(self):
        self.assertEqual(self.cite("il decreto-legge 1° marzo 2020, n. 9")[0], "DECRETO-LEGGE")
        self.assertEqual(self.cite("la legge 7 agosto 1990, n. 241"), ("LEGGE", "7", "agosto", "1990", "241"))
        self.assertEqual(self.cite("del decreto legislativo 18 agosto 2000, n. 267")[0], "DECRETO LEGISLATIVO")

    def test_broken_hyphens_and_plurals(self):
        for words in ("decreto- legge", "decreto -legge", "decreto legge", "decreti-legge"):
            self.assertEqual(self.cite(f"i {words} 20 maggio 1993, n. 148")[0], "DECRETO-LEGGE")

    def test_numbers_split_by_a_space_are_not_read(self):
        self.assertIsNone(citations.CITE.search("decreto legge 27 giugno 1985, n. 3 12, convertito"))
        self.assertEqual(self.cite("legge 7 agosto 1990, n. 241. 2. La")[4], "241")

    def test_royal_decree_laws_are_not_read_as_laws(self):
        self.assertNotEqual(self.cite("regio decreto-legge 3 marzo 1938, n. 680")[0], "LEGGE")


class Audit(unittest.TestCase):
    def test_comments_and_strings_do_not_count(self):
        self.assertFalse(audit.FORBIDDEN.search(audit.code_only('/- sorry /- axiom -/ -/ def s := "sorry" -- admit')))
        self.assertTrue(audit.FORBIDDEN.search(audit.code_only("theorem x : p := by sorry")))

    def run_audit(self, codes):
        """The audit with subprocesses that end with these codes; returns its own exit code."""
        runs = [mock.Mock(returncode=c, stdout="", stderr="") for c in codes]
        with mock.patch.object(audit.subprocess, "run", side_effect=runs), mock.patch.object(sys, "argv", ["audit.py"]), \
                contextlib.redirect_stdout(io.StringIO()), self.assertRaises(SystemExit) as end:
            audit.main()
        return end.exception.code

    def test_a_killed_check_cannot_cancel_an_error(self):
        self.assertEqual(self.run_audit([0, 0]), 0)
        self.assertEqual(self.run_audit([-1, 1]), 1)


class Downloads(unittest.TestCase):
    def fetch(self, failures):
        """One export whose download fails this many times; returns the number of downloads tried."""
        calls = []

        def save(url, path):
            calls.append(url)
            if len(calls) <= failures:
                raise [ConnectionResetError("reset"), ValueError("not a zip")][len(calls) % 2]
            with zipfile.ZipFile(path, "w") as z:
                z.writestr("a.json", "{}")
            return 1

        with tempfile.TemporaryDirectory() as d, mock.patch.multiple(
                fetch_texts, OUT=Path(d), save=save, export=lambda *job: "token", status=lambda token: ({}, "url"),
                expected=lambda *job: 1), mock.patch.object(fetch_texts.time, "sleep"), \
                contextlib.redirect_stdout(io.StringIO()), contextlib.redirect_stderr(io.StringIO()):
            fetch_texts.exports([("PLE", 2000, 2001)])
        return len(calls)

    def test_a_failed_download_is_tried_again(self):
        self.assertEqual(self.fetch(2), 3)

    def test_a_download_that_never_works_is_reported(self):
        with self.assertRaises(SystemExit) as end:
            self.fetch(10 ** 6)
        self.assertIn("export_PLE_2000_2001", str(end.exception.code))


class Index(unittest.TestCase):
    def test_an_archive_older_than_the_index_is_found(self):
        with tempfile.TemporaryDirectory() as d:
            bulk = Path(d) / ".cache" / "bulk"
            bulk.mkdir(parents=True)
            names = []
            with mock.patch.multiple(article, ROOT=Path(d), INDEX=Path(d) / ".cache" / "index.json",
                                     members=lambda: [(bulk / f"{n}.zip", f"{n}/x.json") for n in names]):
                for n in ("first", "second"):
                    names.append(n)
                    (bulk / f"{n}.zip").write_bytes(b"")
                    os.utime(bulk / f"{n}.zip", (0, 0))
                    self.assertEqual(sorted(article.index()), sorted(names))


if __name__ == "__main__":
    unittest.main()
