"""Draws the coverage curves of the README (python3 run.py figure, needs matplotlib)."""
import matplotlib

matplotlib.use("svg")
import matplotlib.pyplot as plt

PANELS = {"Banking2": 473, "SystemMgmt": 310, "Healthcare1": 361, "Healthcare2": 466, "Telecom": 440, "spins": 979}


def draw(values, path):
    plt.rcParams.update({"font.family": "sans-serif", "font.size": 9, "svg.hashsalt": "coverage", "svg.fonttype": "path"})
    figure, axes = plt.subplots(2, 3, figsize=(9, 4.4), sharey=True, layout="constrained")
    for axis, (system, pairs) in zip(axes.flat, PANELS.items()):
        points = sorted((n, 100 * v / pairs) for s, n, v, _ in values if s == system)
        n, share = zip(*points)
        axis.fill_between(n, share, color="#2f6db5", alpha=0.10, linewidth=0)
        axis.plot(n, share, color="#2f6db5", linewidth=1.8, marker="o", markersize=3.5)
        axis.axhline(100, color="#999999", linewidth=0.8, linestyle=(0, (4, 3)))
        axis.set_title(system, fontsize=10, fontweight="bold", loc="left")
        axis.text(0.97, 0.08, f"{pairs} value pairs, all covered by {n[-1]} tests", transform=axis.transAxes, ha="right", color="#555555", fontsize=8)
        axis.set_ylim(0, 108)
        axis.set_xlim(1, n[-1])
        axis.xaxis.get_major_locator().set_params(integer=True)
        axis.spines[["top", "right"]].set_visible(False)
    figure.supxlabel("Number of tests", fontsize=9)
    figure.supylabel("Largest coverage (percent)", fontsize=9)
    figure.savefig(path, metadata={"Date": None}, facecolor="white")
