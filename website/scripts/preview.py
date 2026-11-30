#!/usr/bin/env python3
"""Serve only the built website, at its GitHub Pages project path."""
import argparse
from functools import partial
from http.server import SimpleHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
import re
from urllib.parse import urlsplit

WEBSITE = Path(__file__).resolve().parents[1]
BASE = re.search(r'^baseurl: "([^"]+)"$', (WEBSITE / '_config.yml').read_text(), re.M)[1]


class Handler(SimpleHTTPRequestHandler):
    def do_GET(self):
        path = urlsplit(self.path).path
        if path in ('/', BASE):
            self.send_response(302)
            self.send_header('Location', BASE + '/')
            self.end_headers()
        elif path.startswith(BASE + '/'):
            self.path = self.path[len(BASE):]
            super().do_GET()
        else:
            self.send_error(404)

    def do_HEAD(self):
        if urlsplit(self.path).path.startswith(BASE + '/'):
            self.path = self.path[len(BASE):]
            super().do_HEAD()
        else:
            self.send_error(404)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--port', type=int, default=4321)
    args = parser.parse_args()
    assert (WEBSITE / 'dist/index.html').is_file(), 'Run npm run build --prefix website first.'
    print(f'Local: http://127.0.0.1:{args.port}{BASE}/', flush=True)
    ThreadingHTTPServer(('127.0.0.1', args.port),
                       partial(Handler, directory=str(WEBSITE / 'dist'))).serve_forever()
