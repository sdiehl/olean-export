"""Single declarations and their terms."""

from __future__ import annotations

import json
from typing import Any

from ._native import ffi, string


class Decl:
    """One declaration. `type` and `value` are terms, read only when asked for."""

    def __init__(self, lib, info):
        self._lib, self._info = lib, info
        self.name = info["name"]
        self.kind = info["kind"]
        self.module = info["module"]
        self.row = info["row"]
        self.universes = info["universes"]
        self.type = Expr(lib, info["type"])
        self.value = None if info["value"] is None else Expr(lib, info["value"])

    def __getattr__(self, key: str) -> Any:
        # what only some kinds have: constructors, inductive, params, indices, fields
        try:
            return self._info[key]
        except KeyError:
            raise AttributeError(key) from None

    def __repr__(self) -> str:
        return f"<olean.Decl {self.kind} {self.name}>"

    def __str__(self) -> str:
        return self.pretty()

    def pretty(self, max_chars: int = 0) -> str:
        """The declaration written for reading."""
        return self._print(True, max_chars)

    def exact(self, max_chars: int = 0) -> str:
        """The declaration with every argument and universe written out."""
        return self._print(False, max_chars)

    def _print(self, pretty, max_chars):
        h = self._lib._h
        return string(
            ffi.olean_declaration_str(h, self.name.encode(), pretty, max_chars)
        )


class Expr:
    """A term of the kernel language.

    `kind` is one of `bvar`, `sort`, `const`, `app`, `lam`, `pi`, `let`, `nat`, `str`,
    `proj`, and the other attributes depend on it: `fn` and `arg` for an application,
    `name`, `binder`, `type` and `body` for a binder, `name` and `levels` for a constant.
    Subterms are terms too.
    """

    _TERMS = ("fn", "arg", "type", "body", "expr")
    _LET = ("type", "value", "body")

    def __init__(self, lib, id):
        self._lib, self.id = lib, id

    @property
    def _node(self):
        node = self.__dict__.get("_cached")
        if node is None:
            node = json.loads(string(ffi.olean_expr(self._lib._h, self.id)))
            if node["kind"] != "let" and "value" in node:
                node["literal"] = node.pop("value")
            self.__dict__["_cached"] = node
        return node

    def __getattr__(self, key: str) -> Any:
        if key.startswith("_"):
            raise AttributeError(key)
        node = self._node
        if key == "value" and "literal" in node:
            return node["literal"]
        if key not in node:
            raise AttributeError(f"a {node['kind']} term has no {key}")
        terms = self._LET if node["kind"] == "let" else self._TERMS
        return Expr(self._lib, node[key]) if key in terms else node[key]

    @property
    def children(self) -> list[Expr]:
        """The immediate subterms, in order."""
        node = self._node
        keys = self._LET if node["kind"] == "let" else self._TERMS
        return [Expr(self._lib, node[k]) for k in keys if k in node]

    def spine(self) -> tuple[Expr, list[Expr]]:
        """An application as its head and arguments: `f a b` gives `(f, [a, b])`."""
        head, args = self, []
        while head.kind == "app":
            args.append(head.arg)
            head = head.fn
        return head, args[::-1]

    def constants(self) -> list[str]:
        """The names of the constants the term mentions, sorted."""
        return json.loads(string(ffi.olean_expr_constants(self._lib._h, self.id)))

    def pretty(self, max_chars: int = 0) -> str:
        """The term written for reading."""
        return string(ffi.olean_expr_str(self._lib._h, self.id, True, max_chars))

    def exact(self, max_chars: int = 0) -> str:
        """The term with every argument and universe written out."""
        return string(ffi.olean_expr_str(self._lib._h, self.id, False, max_chars))

    def __str__(self) -> str:
        return self.pretty()

    def __repr__(self) -> str:
        return f"<olean.Expr {self.kind} {self.pretty(60)}>"

    def __eq__(self, other):
        return (
            isinstance(other, Expr) and self._lib is other._lib and self.id == other.id
        )

    def __hash__(self):
        return hash(self.id)
