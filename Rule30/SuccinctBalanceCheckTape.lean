import Rule30.SuccinctBalanceCheckPrint

/-! Forward ordering of the actual slots. The local phase depends only on the number of preceding slots modulo 29. -/
namespace Rule30.Succinct.Charge.Check.Compact
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 5300

open LampStop.Carrier29 (word cells)

def tile (b : Bool) (p : Nat) : List Bool :=
  List.ofFn (fun i : Fin 715 => (word b p).testBit i.val)
def tape : List Bool → Nat → List Bool
  | [],_ => []
  | b::v,p => tile b p ++ tape v (p+5)

theorem tileSize (b : Bool) (p : Nat) : (tile b p).length=715 := List.length_ofFn

theorem tapeSize (v : List Bool) (p : Nat) : (tape v p).length=715*v.length := by
  induction v generalizing p with
  | nil => simp [tape]
  | cons b v ih => rw [tape,List.length_append,ih,tileSize,List.length_cons];omega

theorem tapeAt (v : List Bool) (p i : Nat) (l : i<(tape v p).length) :
    (tape v p)[i]=cells v p i := by
  induction v generalizing p i with
  | nil => simp [tape] at l
  | cons b v ih =>
    change (tile b p ++ tape v (p+5))[i]'l=_
    rw [cells]
    split
    next r =>
      rw [List.getElem_append_left (by rw [tileSize];exact r)]
      simp only [tile,List.getElem_ofFn]
    next r =>
      rw [List.getElem_append_right (by rw [tileSize];omega),ih,tileSize]

theorem tapeJoin (v w : List Bool) (p : Nat) :
    tape (v++w) p=tape v p ++ tape w (p+5*v.length) := by
  induction v generalizing p with
  | nil => simp [tape]
  | cons b v ih =>
    rw [List.cons_append,tape,tape,List.append_assoc,ih,List.length_cons,
      show p+5+5*v.length=p+5*(v.length+1) by omega]

theorem congruent (v : List Bool) {p q : Nat} (h : p%29=q%29) :
    tape v p=tape v q := by
  induction v generalizing p q with
  | nil => rfl
  | cons b v ih =>
    have a : tile b p=tile b q := by
      unfold tile word
      rw [h]
    rw [tape,tape,a,ih (p:=p+5) (q:=q+5) (by omega)]

end Rule30.Succinct.Charge.Check.Compact
