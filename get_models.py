"""Downloads the 24 software models into models/. They belong to the AutoCCAG repository and are not included here."""
import io
import os
import urllib.request
import zipfile

COMMIT = "f57329109359c460aef2c79c363d7b7825818d54"
URL = f"https://codeload.github.com/chuanluocs/AutoCCAG/zip/{COMMIT}"

if __name__ == "__main__":
    target = os.path.join(os.path.dirname(os.path.abspath(__file__)), "models")
    os.makedirs(target, exist_ok=True)
    with urllib.request.urlopen(URL) as response:
        archive = zipfile.ZipFile(io.BytesIO(response.read()))
    for path in archive.namelist():
        folder, name = os.path.split(path)
        # Insurance has a parameter with 31 values, which exceeds a limit of the column solver.
        if "benchmarks_2way" in folder and name.endswith((".model", ".constraints")) and not name.startswith("Insurance"):
            with open(os.path.join(target, name), "wb") as f:
                f.write(archive.read(path))
    print(len([f for f in os.listdir(target) if f.endswith(".model")]), "models")
