import Rule30.HiddenTileRegisterContact

/-! A separate western region carries three control bits. The
eastern population word and these three bits occupy disjoint
parts of the installation. The lower inverse uses the idle pair
through the write. At the last step the generated bit may differ. -/
namespace Rule30.HiddenTile.Register
open Restart (Bits stripe under Past)
open Curtain (size top copy pieces printed)

def mark : Nat := 2^192+2^32*Pace.mark+Pace.mark

def detector : Detector where
  start := -194
  pattern := List.ofFn fun i : Fin 193 => mark.testBit i.val
  nonempty := by intro h;have e := congrArg List.length h;rw [List.length_ofFn,List.length_nil] at e;omega

theorem fires (x : Row) : detector.fires x ↔ Strip x (-194) 193 mark := by
  simp only [Detector.fires,detector,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
  constructor
  · intro h i hi
    exact h ⟨i,by rw [List.length_ofFn];omega⟩
  intro h i
  exact h i.val i.isLt

def target : Row := fun i =>
  if i< -194 then stripe i else mark.testBit (i+194).toNat

def tape (b c d : Bool) : Row := fun i =>
  if i< -3 then under (fun _ => pair d c) (-2) 1 target i
  else if i= -3 then d else if i= -2 then c else !b

def lower (n k : Nat) (b c d : Bool) :=
  under drive 0 (write k n) (tape b c d)

def board (k : Nat) (w : Bits) (b c d : Bool) : Row := fun i =>
  if i<lip k w.length then lower w.length k b c d i
  else copy (size w.length) (pieces k w) (i-23)

def Prepared (x : Row) (k : Nat) (w : Bits) (b c d : Bool) :=
  ∀ i, i<top (size w.length)+23 → x i=board k w b c d i

variable {x : Row} {k : Nat} {w : Bits} {b c d : Bool}

theorem Prepared.upper (a : Prepared x k w b c d) : Upper x k w := by
  let p := copy (size w.length) (pieces k w)
  let y : Row := fun i => if i+23<lip k w.length then p i else x (i+23)
  refine ⟨y,(printed _ _).congr ?_,?_⟩
  · intro i hi
    dsimp only [y]
    split
    · rfl
    rename_i h
    rw [a _ (by unfold top;omega),board,if_neg h]
    rw [show i+23-23=i by omega]
  intro i hi
  dsimp only [y]
  rw [if_neg (by omega),show i-23+23=i by omega]

theorem Prepared.low (a : Prepared x k w b c d) :
    ∀ i, i< -(↑(write k w.length):Int) →
      x i=under drive 0 (write k w.length) (tape b c d) i := by
  intro i hi
  rw [a i (by unfold top size;omega),board,lip,if_pos hi]
  rfl

theorem tail (b c d : Bool) : Past (tape b c d) (-200) := by
  have f : Past target (-196) := by
    intro i hi
    rw [target,if_pos (by omega)]
    rfl
  have g := f.underneath (j:= -2) (by decide) (fun _ => pair d c) 1
  intro i hi
  rw [tape,if_pos (by omega)]
  exact g i (by omega)

end Rule30.HiddenTile.Register
