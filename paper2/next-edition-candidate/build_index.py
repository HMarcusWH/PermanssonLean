"""Regenerate the candidate index from its source checkout, without compilation claims."""
from pathlib import Path
import sys
root=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(root))
from verification.research.next_edition_concordance import write_inventory,validate_generated
write_inventory(root)
print(validate_generated(root))
