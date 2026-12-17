import Rule30.GridWireRegister

/-!
The Peres gate sends (b,c,d) to (b,b XOR c,d XOR (b AND c)).
Its three outputs occupy adjacent cells. The next application accepts
all eight possible triples in exactly that physical representation.
-/
namespace Rule30.Grid.Wire.Peres
open Register (Four read drive above)

structure Data where
  b : Bool
  c : Bool
  d : Bool
deriving DecidableEq, Repr

def gate (p : Data) : Data := ⟨p.b,p.b ^^ p.c,p.d ^^ (p.b && p.c)⟩
def raw (p : Data) : Four := ⟨true,p.b,p.c,p.d⟩
def initial (p : Data) : Four := ⟨true,p.b,!p.c,p.d⟩
def stage (p : Data) : Four := ⟨true,!p.b,!(p.b ^^ p.c),!(p.b ^^ p.d)⟩

theorem reversible (p : Data) :
    gate (gate p)={p with d := p.d ^^ p.b} ∧ gate (gate (gate (gate p)))=p := by
  have f : ∀ b c d,
      let x : Data := ⟨b,c,d⟩
      gate (gate x)={x with d := x.d ^^ x.b} ∧ gate (gate (gate (gate x)))=x := by decide
  exact f p.b p.c p.d

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem register (p : Data) :
    drive (initial p) 0 112=initial p ∧
    drive (initial p) 0 52=raw p ∧
    drive (initial p) 0 6=⟨true,!p.b,p.c,!(p.c ^^ p.d)⟩ ∧
    drive (initial p) 0 7=⟨false,p.b,!p.c,(p.b || p.c) ^^ p.d⟩ ∧
    drive (initial p) 0 8=stage p ∧ drive (initial p) 0 9=raw (gate p) := by
  have f : ∀ b c d,
      let q : Data := ⟨b,c,d⟩
      drive (initial q) 0 112=initial q ∧
      drive (initial q) 0 52=raw q ∧
      drive (initial q) 0 6=⟨true,!b,c,!(c ^^ d)⟩ ∧
      drive (initial q) 0 7=⟨false,b,!c,(b || c) ^^ d⟩ ∧
      drive (initial q) 0 8=stage q ∧ drive (initial q) 0 9=raw (gate q) := by decide +kernel
  exact f p.b p.c p.d

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem sequences (p : Data) :
    drive (raw p) 52 69=raw (gate p) ∧
    drive (raw p) 9 47=raw (gate p) ∧
    drive (raw (gate (gate p))) 56 108=raw p := by
  have f : ∀ b c d,
      let q : Data := ⟨b,c,d⟩
      drive (raw q) 52 69=raw (gate q) ∧
      drive (raw q) 9 47=raw (gate q) ∧
      drive (raw (gate (gate q))) 56 108=raw q := by decide +kernel
  exact f p.b p.c p.d

end Rule30.Grid.Wire.Peres
