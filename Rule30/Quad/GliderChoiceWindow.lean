import Rule30.Quad.GliderChoiceStages

/-! Intermediate cuts for the second pair of cells. At tick 34 the
selected member has changed. At tick 41 both have returned. The
altered and erase cuts are for separate causal tests. -/
namespace Rule30.Quad.Glider.Choice
open Ruler Packet
open Table (Cut)

def length (p : Bool) := if p then 2751 else 2749
def pos (p : Bool) := if p then 2724 else 2712
def edge (p : Bool) := progress (Table.begin true false p) 34 (length p)
def restored (p : Bool) := progress (Table.begin true false p) 41 2725
def erase (p : Bool) : Cut := ⟨34,length p,(edge p).raw ^^^ (1 <<< pos p)⟩
def early (p : Bool) := if p then 10 else 3
def altered (p : Bool) := tile data (early p) ^^^ (1 <<< 2750)
def trigger (p : Bool) : Cut := ⟨46,2753,evolve (altered p) (46-early p)⟩

end Rule30.Quad.Glider.Choice
