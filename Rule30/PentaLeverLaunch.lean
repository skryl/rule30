import Rule30.HiddenTileBalanceCode

/-! A five-site input in a period-26 eastern half-line can either
leave the carrier idle forever or launch the standard Balance seam. -/
namespace Rule30.HiddenTile.Balance.Lever
open Pace Pace.Piece
open Ruler (frame)
set_option Elab.async false

def header (a : Bool) (i : Int) :=
  if i=76 ∨ i=80 ∨ i=82 then a else
  if i=77 ∨ i=79 then !a else lane false 0 i
def source (a : Bool) (k : Nat) (w : List Bool) : Row := fun i =>
  if i<launch k w.length then raw k w i else header a (i-launch k w.length)
def panel (a : Bool) (k : Nat) (w : List Bool) : Row := fun i =>
  if i<port k w.length then board k w i else source a k w i

theorem east (a : Bool) (k : Nat) (w : List Bool) (t : Nat) :
    ∀ i≥port k w.length, frame (panel a k w) t i=frame (source a k w) t i := by
  apply Ruler.same
  intro i hi
  rw [panel,if_neg (by omega)]

theorem ready (a : Bool) (k : Nat) (w : List Bool) :
    Cold (source a k w) (launch k w.length) 0 (pieces k w) := by
  apply cold
  intro i hi
  dsimp [source,raw]
  rw [if_pos (by omega),if_pos (by omega),show
    (launch k w.length-↑(width (pieces k w))+↑i-
      (launch k w.length-↑(width (pieces k w)))).toNat=i by omega]

def key := 0x1ca53f47294fd1ca53f47294fd1ca53f47294f8aca53f47294fd1ca53f4

set_option maxHeartbeats 1500000 in
theorem keyBits : ∀ i : Fin 234,header false i.val=key.testBit i.val := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem phaseCheck : ∀ i : Fin 68,(roll key i.val)%4=clock false i.val%4 := by
  decide +kernel

theorem approach (k : Nat) (w : List Bool) (t : Nat) (h : t≤68) :
    Cold (frame (source false k w) t) (launch k w.length) t (pieces k w) ∧
      Strip (frame (source false k w) t) (launch k w.length) (234-2*t) (roll key t) := by
  induction t with
  | zero =>
    rw [Ruler.origin]
    refine ⟨ready _ _ _,?_⟩
    intro i hi
    rw [source,if_neg (by omega),show
      launch k w.length+↑i-launch k w.length=↑i by omega]
    exact keyBits ⟨i,hi⟩
  | succ t ih =>
    obtain ⟨c,v⟩ := ih (by omega)
    rw [show 234-2*(t+1)=234-2*t-2 by omega]
    exact ⟨c.next (v.trim (by omega) (phaseCheck ⟨t,h⟩)),v.next⟩

theorem pulse (k : Nat) (w : List Bool) :
    Hot (frame (source false k w) 68) (launch k w.length) (pieces k w) := by
  obtain ⟨c,r⟩ := approach k w 68 (by decide)
  have ok : 15<seam.count ∧ seam.width 15≤234-2*68 ∧
      (roll key 68)%2^(seam.width 15)=seam.value 15 := by decide +kernel
  exact ⟨c.phase_eq (by decide),15,ok.1,r.trim ok.2.1 ok.2.2⟩

theorem laneAll (k : Nat) (w : List Bool) (t : Nat) :
    ∀ i≥launch k w.length,
      frame (source true k w) t i=lane false t (i-launch k w.length) := by
  induction t with
  | zero =>
    intro i hi
    rw [Ruler.origin,source,if_neg (by omega),header]
    split
    · rename_i e;rcases e with e|e|e <;> rw [e] <;> rfl
    split
    · rename_i e;rcases e with e|e <;> rw [e] <;> rfl
    rfl
  | succ t ih =>
    intro i hi
    rw [advance,ih i hi,ih (i+1) (by omega),ih (i+2) (by omega),lane_next,
      show i+1-launch k w.length=i-launch k w.length+1 by omega,
      show i+2-launch k w.length=i-launch k w.length+2 by omega]

theorem resting (k : Nat) (w : List Bool) (t : Nat) :
    Cold (frame (source true k w) t) (launch k w.length) t (pieces k w) := by
  induction t with
  | zero => rw [Ruler.origin];exact ready _ _ _
  | succ t ih =>
    apply ih.next
    intro i hi
    rw [laneAll _ _ _ _ (by omega),lane,show
      ((launch k w.length+↑i-launch k w.length)%26).toNat=i by omega]
    change _=Nat.testBit (clock false t%2^2) i
    rw [Nat.testBit_mod_two_pow]
    simp [hi]

end Rule30.HiddenTile.Balance.Lever
