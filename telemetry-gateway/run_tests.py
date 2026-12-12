#!/usr/bin/env python3
"""Test entry point that works under isolated mode (``python3 -I``).

Usage (from the repository root)::

    python3 -I run_tests.py

Isolated mode ignores ``PYTHONPATH`` and cwd-based path hints, so this runner
puts the repository root on ``sys.path`` itself before handing control to
``unittest``. Only the standard library is used.
"""

import os
import sys
import unittest

if __name__ == "__main__":
    root = os.path.dirname(os.path.abspath(__file__))
    if root not in sys.path:
        sys.path.insert(0, root)
    loader = unittest.TestLoader()
    suite = loader.discover(os.path.join(root, "tests"),
                            top_level_dir=root, pattern="test_*.py")
    result = unittest.TextTestRunner(verbosity=2).run(suite)
    sys.exit(0 if result.wasSuccessful() else 1)
