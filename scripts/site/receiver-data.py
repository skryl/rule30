"""Constants for the receiver lab. Generate initial material only."""
from pathlib import Path
import sys

root = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(root))

from research.compass_queue.flare_prefix.compass_queue_flare_prefix import LEFT
from research.hidden_tile.live.hidden_tile_live import preview
from research.watch_head_canal.dock_seed.watch_head_canal_dock_seed import extended
from research.watch_head_canal.frontier.watch_head_canal_frontier import SEEDS
from research.watch_head_canal.lane_full.watch_head_canal_lane_full import west as lane_west

strip = lane_west(78600)[1]
live = preview(16).data[:-1]
(root / "docs" / "halt-receiver-data.mjs").write_text(
    "// Initial cells from scripts/site/receiver-data.py. All outputs come from the orbit.\n"
    f"export const common={extended():#x}n;\n"
    f'export const west="{LEFT}";\n'
    f"export const seeds=[{','.join(map(str, SEEDS))}];\n"
    f"export const switches={int(live[::-1], 2):#x}n;\n"
    f'export const shore="{strip[-1200:]}";\n'
    f"export const coast={int(strip[::-1], 2):#x}n;\n"
)
