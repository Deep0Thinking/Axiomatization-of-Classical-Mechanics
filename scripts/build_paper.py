#!/usr/bin/env python3
"""Build and check the complete manuscript from paper/."""
from pathlib import Path
import shutil
import subprocess
import sys

from paper_validation import EDITIONS, write_manifest

ROOT = Path(__file__).resolve().parents[1]
PAPER = ROOT / 'paper'
BUILD = ROOT / 'tmp/pdfs'
PDF = ROOT / 'output/pdf'


def edition(name):
    subprocess.run(['latexmk', '-pdf', '-interaction=nonstopmode',
                    '-halt-on-error', f'-outdir={BUILD}', f'{name}.tex'],
                   cwd=PAPER, check=True)
    shutil.copy2(BUILD / f'{name}.pdf', PDF / f'{name}.pdf')


def main():
    BUILD.mkdir(parents=True, exist_ok=True)
    PDF.mkdir(parents=True, exist_ok=True)
    for name in EDITIONS:
        edition(name)
    subprocess.run([sys.executable, ROOT / 'scripts/check_paper_logs.py'],
                   cwd=ROOT, check=True)
    write_manifest()
    print('Built and checked output/pdf/aocm.pdf.')


if __name__ == '__main__':
    main()
