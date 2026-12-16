import Rule30.CyclicScanHornSimulation

/-! Both writes on fixed physical sites. The first turns the complemented site seven into b. The second preserves it and turns the complemented site five into a. Every waiting return exposes both values again. -/
namespace Rule30.CyclicScan.Horn
open HiddenTile.Holly
open HiddenTile.Holly.Home.Nine
set_option Elab.async false

variable {x y : Row} {p q j : Nat} {a b : Bool} {i : Phase}

def visit (x : Row) (j : Nat) := run x (tick j)

def slots (x : Row) (s : Phase) : Prop :=
  x (-7)=false ∧ x (-6)=false ∧ x (-5)=false ∧ x (-4)=false ∧ x (-3)=true ∧
  x 0=(data s).testBit 0 ∧ x 3=(data s).testBit 3 ∧ x 4=(data s).testBit 4 ∧
  x 5=(data s).testBit 5 ∧ x 7=(data s).testBit 7

theorem controls (h : Held x (turn (opcode 5) y) i) :
    Rule30.Packet.Has x (-19) 19 327684 := by
  have g := safe 0
  change (guard 327684 && true)=true at g
  have r : guard 327684=true := by simpa using g
  let z := issue (opcode 5).alt 1031 (load (opcode 5).post y)
  exact (Routing.Op.readied (shielded r) (y:=load [0,0,0,0] z) h.base).1

theorem Ready.slots (g : Ready x p q a b) (j : Nat) :
    Horn.slots (visit x j) (label p q a b j) := by
  have u := (g.here j).ready
  rw [probe] at u
  have h := controls u
  have t : 8≤width (label p q a b j) := (by decide : ∀i,8≤width i) _
  exact ⟨(h 12 (by decide)).symm,(h 13 (by decide)).symm,(h 14 (by decide)).symm,
    (h 15 (by decide)).symm,(h 16 (by decide)).symm,(u.word 0 (by omega)).symm,
    (u.word 3 (by omega)).symm,(u.word 4 (by omega)).symm,(u.word 5 (by omega)).symm,
    (u.word 7 (by omega)).symm⟩

theorem stored {p q j : Nat} (l : 2≤j) (h : j<early p q) (a b : Bool) :
    label p q a b j=register a b := by
  rw [label,if_neg (by omega),if_neg (by omega),if_pos h]

theorem Ready.retains (g : Ready x p q a b) (l : 2≤j) (h : j<early p q) :
    visit x j 5=a ∧ visit x j 7=b := by
  have s := g.slots j
  rw [stored l h] at s
  obtain ⟨_,_,_,_,_,_,_,_,c,d⟩ := s
  rw [c,d]
  cases a <;> cases b <;> decide

theorem Ready.produced (g : Ready x p q a b) :
    visit x 0 7=(!b) ∧ visit x 1 7=b ∧ visit x 1 5=(!a) ∧
      visit x 2 7=b ∧ visit x 2 5=a := by
  obtain ⟨_,_,_,_,_,_,_,_,_,k⟩ := g.slots 0
  obtain ⟨_,_,_,_,_,_,_,_,s,t⟩ := g.slots 1
  obtain ⟨v,w⟩ := g.retains (j:=2) (by decide) (by have := dates p q;omega)
  rw [k,t,s,w,v]
  change (data (initial a b)).testBit 7=(!b) ∧ (data (middle a b)).testBit 7=b ∧
    (data (middle a b)).testBit 5=(!a) ∧ b=b ∧ a=a
  cases a <;> cases b <;> decide

end Rule30.CyclicScan.Horn
