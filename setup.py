import re
from pathlib import Path

from setuptools import setup
from setuptools_rust import Binding, RustExtension

version = re.search(r'^version = "(.+)"', Path("Cargo.toml").read_text(), re.M)[1]

setup(
    version=version,
    packages=["olean"],
    package_dir={"": "python"},
    package_data={"olean": ["py.typed"]},
    rust_extensions=[
        RustExtension(
            "olean.olean",
            path="crates/olean-ffi/Cargo.toml",
            binding=Binding.NoBinding,
            py_limited_api=True,
        )
    ],
    options={"bdist_wheel": {"py_limited_api": "cp39"}},
    zip_safe=False,
)
