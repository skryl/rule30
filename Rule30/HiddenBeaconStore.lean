import Rule30.HiddenBeaconCheck

/-!
Two orientations of the 26-cell store.  Relative to a common background
one hides the cell at offset 25, the other the cell at offset 9 in
different temporal phases. The shifted tile boundary keeps the whole
footprint of each stored bit in its own block.
-/
namespace Rule30.HiddenBeacon
open HiddenTile
open Ruler (frame)

def slot (b : Bool) : Nat := if b then 9 else 25
def phase (b : Bool) (q : Nat) : Nat := if b then q+13 else q

def cell (b a : Bool) (q i : Nat) :=
  (clock false (phase b q)).testBit ((slot b+1+i)%26) ^^
    ((clock a q).testBit i ^^ (clock false q).testBit i)

def across (b a c : Bool) (q i : Nat) :=
  if i<26 then cell b a q i else cell b c q (i-26)

set_option maxHeartbeats 10000000 in
theorem stable : ∀ b a c, ∀ q : Fin 17, ∀ i : Fin 26,
    cell b a (q.val+1) i.val =
    localRule (across b a c q.val i.val) (across b a c q.val (i.val+1))
      (across b a c q.val (i.val+2)) := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem clear : ∀ b a c, ∀ q : Fin 17, ∀ i : Fin 26, ¬∀ r : Fin 7,
    across b a c q.val (i.val+r.val)=(51:Nat).testBit r.val := by
  decide +kernel

/-- The rightmost site of block zero is s. -/
def store (b : Bool) (s : Int) (f : Int → Bool) (q : Nat) : Row :=
  fun i => cell b (f ((i-s+25)/26)) q ((i-s+25)%26).toNat

theorem reduce (b a : Bool) {q r : Nat} (h : q%17=r%17) (i : Nat) :
    cell b a q i = cell b a r i := by
  unfold cell clock
  rw [h,show phase b q%17=phase b r%17 by unfold phase; split <;> omega]

theorem atOffset (b : Bool) (s : Int) (f : Int → Bool) (q : Nat) (i : Int)
    (r : Nat) (hr : r≤6) :
    store b s f q (i+r)=across b (f ((i-s+25)/26)) (f ((i-s+25)/26+1)) (q%17)
      (((i-s+25)%26).toNat+r) := by
  unfold store across
  rw [reduce b _ (Nat.mod_mod q 17).symm]
  split
  · rw [show (i+↑r-s+25)/26=(i-s+25)/26 by omega,
      show ((i+↑r-s+25)%26).toNat=((i-s+25)%26).toNat+r by omega]
  · rw [show (i+↑r-s+25)/26=(i-s+25)/26+1 by omega,
      show ((i+↑r-s+25)%26).toNat=((i-s+25)%26).toNat+r-26 by omega]

theorem keeps (b : Bool) (s : Int) (f : Int → Bool) (q t : Nat) :
    frame (store b s f q) t=store b s f (q+t) := by
  induction t with
  | zero => rw [Ruler.origin,Nat.add_zero]
  | succ t ih =>
    funext i
    have a := stable b (f ((i-s+25)/26)) (f ((i-s+25)/26+1))
      ⟨(q+t)%17,by omega⟩ ⟨((i-s+25)%26).toNat,by omega⟩
    have w := atOffset b s f (q+t) i 0 (by decide)
    simp only [Int.natCast_zero,Int.add_zero,Nat.add_zero] at w
    have w1 := atOffset b s f (q+t) i 1 (by decide)
    have w2 := atOffset b s f (q+t) i 2 (by decide)
    simp only [Int.natCast_one] at w1
    rw [show ((2:Nat):Int)=2 by decide] at w2
    dsimp only at a
    rw [advance,ih,w,w1,w2,←a,store]
    exact reduce b _ (by omega) _

theorem safe (b : Bool) (s : Int) (f : Int → Bool) (q : Nat) (i : Int) :
    ¬Word (store b s f q) i := by
  intro w
  apply clear b (f ((i-s+25)/26)) (f ((i-s+25)/26+1))
    ⟨q%17,by omega⟩ ⟨((i-s+25)%26).toNat,by omega⟩
  intro r
  rw [←w _ r.isLt,atOffset _ _ _ _ _ _ (by omega)]

theorem silent (b : Bool) (s : Int) (f : Int → Bool) (q t : Nat) :
    ¬Alarm (run (store b s f q) t) := by
  rintro ⟨i,w⟩
  apply safe b s f (q+t) (2*↑i.val-↑t)
  rw [←keeps b s f q t]
  intro k hk
  rw [frame,show 2*↑i.val-(t:Int)+↑k+↑t=2*↑i.val+↑k by omega]
  exact w k hk

end Rule30.HiddenBeacon
