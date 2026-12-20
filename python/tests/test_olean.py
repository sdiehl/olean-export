import importlib.util
import unittest
from pathlib import Path

import olean

BUILD = Path(__file__).parents[2] / "crates/olean-export/tests/cases/build"
ATTRS = BUILD.parent / "ext/4.35.0/Attrs.olean"


def has(module):
    return importlib.util.find_spec(module) is not None


class Tables(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.lib = olean.load("Top", path=BUILD)
        cls.decls = cls.lib.declarations(exact=True, values=True).to_pydict()
        cls.row = {name: i for i, name in enumerate(cls.decls["name"])}

    def cell(self, name, column):
        return self.decls[column][self.row[name]]

    def test_declarations(self):
        self.assertEqual(len(self.lib), len(self.row))
        self.assertEqual(self.cell("N.add_zero", "kind"), "theorem")
        self.assertEqual(self.cell("N.add_zero", "module"), "Base")
        self.assertEqual(
            self.cell("N.add_zero", "type"), "∀ (m : N), N.add m N.zero = m"
        )
        self.assertEqual(
            self.cell("N.add_zero", "type_exact"),
            "∀ (m : N), Eq.{1} N (N.add m N.zero) m",
        )
        self.assertEqual(self.cell("N.add_zero", "value"), "fun (m : N) => Eq.refl m")
        self.assertIsNone(self.cell("choice", "value"))
        self.assertEqual(self.cell("N.add_zero", "line"), 28)
        self.assertEqual(self.cell("Pair", "universes"), 2)
        self.assertTrue(self.cell("Pair", "structure"))
        self.assertTrue(self.cell("letty", "noncomputable"))
        self.assertEqual(self.cell("two", "reducibility"), "reducible")
        self.assertIsNone(self.cell("letty", "reducibility"))

    def test_max_chars(self):
        types = self.lib.declarations(max_chars=20).to_pydict()["type"]
        self.assertLess(max(map(len, types)), 30)

    def test_dependencies(self):
        edges = self.lib.dependencies().to_pylist()
        name = self.decls["name"]
        uses = {(name[e["source"]], name[e["target"]]): e for e in edges}
        self.assertTrue(uses["N.add_zero", "Eq"]["in_type"])
        self.assertFalse(uses["N.add_zero", "Eq"]["in_value"])
        self.assertEqual(
            (
                uses["N.add_zero", "Eq.refl"]["in_type"],
                uses["N.add_zero", "Eq.refl"]["in_value"],
            ),
            (False, True),
        )
        self.assertIn(("letty", "N.add"), uses)
        self.assertIn(("Even.succ", "Odd"), uses)

    def test_modules(self):
        modules = self.lib.modules().to_pydict()
        self.assertEqual(modules["module"], ["Base", "Top"])
        self.assertEqual(sum(modules["declarations"]), len(self.lib))
        self.assertEqual(
            self.lib.imports().to_pylist(), [{"module": "Top", "import": "Base"}]
        )

    def test_lookup(self):
        lib = self.lib
        self.assertIn("N.add", lib)
        self.assertNotIn("N.sub", lib)
        self.assertIsNone(lib.get("N.sub"))
        with self.assertRaises(KeyError):
            _ = lib["N.sub"]
        d = lib["N.add_zero"]
        self.assertEqual((d.kind, d.module, d.universes), ("theorem", "Base", []))
        self.assertEqual(d.row, self.row["N.add_zero"])
        self.assertEqual(str(d), "theorem N.add_zero : ∀ (m : N), N.add m N.zero = m")
        self.assertEqual(lib["N"].constructors, ["N.zero", "N.succ"])
        self.assertEqual(lib["N.succ"].inductive, "N")

    def test_terms(self):
        ty = self.lib["N.add_zero"].type
        self.assertEqual((ty.kind, ty.name, ty.binder), ("pi", "m", "default"))
        self.assertEqual(ty.type.name, "N")
        head, args = ty.body.spine()
        self.assertEqual((head.kind, head.name, head.levels), ("const", "Eq", ["1"]))
        self.assertEqual([a.kind for a in args], ["const", "app", "bvar"])
        self.assertEqual(args[2].index, 0)
        self.assertEqual(ty.constants(), ["Eq", "N", "N.add", "N.zero"])
        self.assertEqual(ty.exact(), "∀ (m : N), Eq.{1} N (N.add m N.zero) m")
        self.assertEqual(ty.type, self.lib["N.add"].type.type)
        let = self.lib["letty"].value.body
        self.assertEqual(let.kind, "let")
        self.assertEqual(str(let.value), "N.add #0 #0")
        self.assertEqual(len(let.children), 3)
        with self.assertRaises(AttributeError):
            _ = ty.fn

    def test_extensions(self):
        self.assertIn("reducibility", self.lib.extensions("Top"))
        ext = olean.extensions(ATTRS)
        self.assertTrue(ext["docstrings"])
        self.assertTrue(ext["simp"])

    def test_errors(self):
        with self.assertRaisesRegex(olean.OleanError, "Nope"):
            olean.load("Nope", path=BUILD)
        with self.assertRaises(olean.OleanError):
            olean.extensions(BUILD / "missing.olean")


class Arrow(unittest.TestCase):
    def setUp(self):
        self.lib = olean.load("Top", path=BUILD)
        self.table = self.lib.declarations()

    @unittest.skipUnless(has("pyarrow"), "pyarrow not installed")
    def test_pyarrow(self):
        t = self.table.to_arrow()
        t.validate(full=True)
        self.assertEqual(t.schema.names, self.table.columns)
        self.assertEqual(t.to_pydict(), self.table.to_pydict())
        # the data outlives the table and the library it came from
        del self.table, self.lib
        self.assertIn("N.add_zero", t["name"].to_pylist())

    @unittest.skipUnless(has("polars"), "polars not installed")
    def test_polars(self):
        df = self.table.to_polars()
        self.assertEqual(df.to_dict(as_series=False), self.table.to_pydict())
        edges = self.lib.dependencies().to_polars()
        self.assertLess(edges["target"].max(), len(df))

    @unittest.skipUnless(has("pandas"), "pandas not installed")
    def test_pandas(self):
        df = self.table.to_pandas()
        self.assertEqual(list(df.columns), self.table.columns)
        self.assertEqual(len(df), len(self.table))


if __name__ == "__main__":
    unittest.main()
