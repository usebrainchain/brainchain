import argparse
import hashlib
import io
import json
from pathlib import Path
import re
import urllib.request
import zipfile

ROOT = Path(__file__).resolve().parent
ARCHIVES = [
    ("sha512", "https://csrc.nist.gov/CSRC/media/Projects/Cryptographic-Algorithm-Validation-Program/documents/shs/shabytetestvectors.zip", 4909729, "929ef80b7b3418aca026643f6f248815913b60e01741a44bba9e118067f4c9b8"),
    ("shake256", "https://csrc.nist.gov/CSRC/media/Projects/Cryptographic-Algorithm-Validation-Program/documents/sha3/shakebytetestvectors.zip", 2116268, "debfebc3157b3ceea002b84ca38476420389a3bf7e97dc5f53ea4689a16de4c7"),
]
FILES = [
    ("sha512", "shabytetestvectors/SHA512ShortMsg.rsp", 36800, "e53a36c03609e5a3e3cc4b6e117a499db7864c23ec825c6cec99503a45f40764", [0, 1, 32, 64, 111, 112, 127, 128]),
    ("sha512", "shabytetestvectors/SHA512LongMsg.rsp", 1687845, "b1f3f05d5c209777954d49521d7ea1349447c36a0c52849e044bc397a27dd410", [227]),
    ("shake256", "SHAKE256ShortMsg.rsp", 100843, "a21dd9180a0f0139fa8d4056919f8194ddaca2f36dc5aafa70723682099d64f5", [0, 1, 32, 64, 128, 135, 136, 137, 256]),
    ("shake256", "SHAKE256LongMsg.rsp", 1420945, "f7881838fa013853993bf7e0814de0ab53ee93a4dbc2b7bce5bed7cc81e6985f", [273]),
    ("shake256", "SHAKE256VariableOut.rsp", 458545, "90fb72336900b22284477b76d0868fc2822ae42a114079c6c8a7fbda12eb52ca", [2, 24, 39, 64, 136, 137, 200, 250]),
]


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--cache", type=Path, default=ROOT / ".cache/nist")
    parser.add_argument("--out", type=Path, default=ROOT / "vectors.json")
    parser.add_argument("--offline", action="store_true")
    args = parser.parse_args()
    if args.out.exists():
        raise ValueError("Output exists")
    args.cache.mkdir(parents=True, exist_ok=True)
    archives = {}
    for algorithm, url, size, expected_hash in ARCHIVES:
        path = args.cache / url.rsplit("/", 1)[1]
        if path.exists():
            assert path.stat().st_size == size
            data = path.read_bytes()
        else:
            assert not args.offline
            request = urllib.request.Request(url, headers={"User-Agent": "Mozilla/5.0"})
            with urllib.request.urlopen(request, timeout=60) as response:
                data = response.read(size + 1)
            assert len(data) == size and hashlib.sha256(data).hexdigest() == expected_hash
            with path.open("xb") as output:
                output.write(data)
        assert len(data) == size and hashlib.sha256(data).hexdigest() == expected_hash
        archives[algorithm] = zipfile.ZipFile(io.BytesIO(data))
    sources, cases = [], []
    for algorithm, name, size, expected_hash, lengths in FILES:
        data = archives[algorithm].read(name)
        assert len(data) == size and hashlib.sha256(data).hexdigest() == expected_hash
        sources.append({"algorithm": algorithm, "name": name, "bytes": size, "sha256": expected_hash})
        text = data.decode().replace("\r\n", "\n")
        records = [dict(re.findall(r"^(COUNT|Len|Outputlen|Msg|MD|Output) = (.+)$", block, re.M)) for block in text.split("\n\n")]
        records = [record for record in records if "MD" in record or "Output" in record]
        variable = "VariableOut" in name
        for length in lengths:
            matches = [record for record in records if int(record["Outputlen" if variable else "Len"]) == length * 8]
            assert matches
            record = matches[0]
            message = bytes.fromhex(record["Msg"])
            if not variable and length == 0:
                message = b""
            digest = bytes.fromhex(record.get("MD", record.get("Output")))
            assert len(message) == (32 if variable else length)
            assert len(digest) == (length if variable else 64 if algorithm == "sha512" else 32)
            cases.append({"name": f"nist-{Path(name).stem}-{record.get('COUNT', record.get('Len'))}", "algorithm": algorithm, "source": name, "selector": {"COUNT": int(record["COUNT"])} if variable else {"Len": int(record["Len"])}, "inputHex": message.hex(), "outputHex": digest.hex(), "outputBytes": len(digest)})
    report = {"version": 1, "origin": "NIST CAVP byte-oriented sample hash vectors", "archives": [{"algorithm": algorithm, "url": url, "bytes": size, "sha256": digest} for algorithm, url, size, digest in ARCHIVES], "files": sources, "cases": cases, "limitations": "Selected public known-answer cases; this does not constitute CAVP validation."}
    with args.out.open("x") as output:
        output.write(json.dumps(report, indent=2) + "\n")
    print(json.dumps({"selectedCases": len(cases)}))


if __name__ == "__main__":
    try:
        main()
    except Exception:
        raise SystemExit("Vector preparation failed; verify source hashes, cache and fresh output path.") from None
