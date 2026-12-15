import Rule30.WatchHeadBeaconWidth

/-!
Read the binary delay directly. Skip the first one of the
half-width. Copy the second one and invert the next four bits.
At a fixed offset from the high end paste a physical count.
All other bits are zero. The two pieces never overlap.
-/
namespace Rule30.HeadBeacon
open Rotor.Front.Pair.Compass.Pulse (Word)
open HeadRom (body digit cost count duration slot)

def fresh (n : Nat) := n.log2==secondOne n+8
def paste (n : Nat) := n.log2-(if fresh n then 3 else 8)

def timingBit (n : Nat) (f : Nat → Bool) (i : Nat) :=
  let r := secondOne n
  if i<r then false else
  if i=r then true else
  if i<r+5 then !n.testBit i else
  if i<paste n then false else f (i-paste n)

def wait (z : Word) (j : Nat) (b : Bool) (w v : Word) :=
  period z*(cost j b w+duration (j+1) w v)

theorem emptyAfter {o r : Nat} (h : o<r) (b : Bool) (w : Word) :
    fresh (fields o r (b::w))=w.isEmpty := by
  rw [fresh,second h,ceiling h,Bool.eq_iff_iff,beq_iff_eq]
  cases w <;> simp <;> omega

theorem offset {o r : Nat} (h : o<r) (b : Bool) (w : Word) :
    paste (fields o r (b::w))=r+5+5*(w.length-1) := by
  rw [paste,emptyAfter h,ceiling h]
  cases w <;> simp <;> omega

theorem invert (b : Bool) (w : Word) (k : Nat) (a : k<5) :
    (31-digit b w.head?).testBit k=
      if k=0 then true else !(body (b::w)+1).testBit k := by
  have low : digit b w.head?+1<2^5 := by
    have := HeadRom.digits b w.head?
    omega
  have g : body (b::w)+1=2^5*body w+(digit b w.head?+1) := by rw [body];omega
  rw [g,Nat.testBit_two_pow_mul_add _ low k,if_pos a]
  have e (h : Option Bool) : ∀ b : Bool,∀ i : Fin 5,
      (31-digit b h).testBit i.val=
        if i.val=0 then true else !(digit b h+1).testBit i.val := by
    cases h with
    | none => decide +kernel
    | some c => cases c <;> decide +kernel
  exact e w.head? b ⟨k,a⟩

theorem intervalStart (z : Word) (j : Nat) (b : Bool) (w : Word) :
    origin z (slot (j+1) w)=paste (fields (order z.length) (origin z j) (b::w)) := by
  rw [offset (padding z j)]
  unfold slot origin;omega

theorem lowRoom (r d p : Nat) (a : r+5≤p) (l : d<32) : 2^r*d<2^p := by
  have g : 2^(r+5)≤2^p := Nat.pow_le_pow_right (by decide) a
  rw [Nat.pow_add] at g
  exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left l (Nat.two_pow_pos _)) g

theorem parts (z : Word) (j : Nat) (b : Bool) (w v : Word) :
    wait z j b w v=2^origin z (slot (j+1) w)*count w v+
      2^origin z j*(31-digit b w.head?) := by
  rw [wait,duration,cost,Nat.mul_add,←Nat.mul_assoc,←Nat.mul_assoc,unit,unit,Nat.add_comm]

theorem pattern {o r : Nat} (a : o<r) (b : Bool) (w : Word) (c i : Nat) :
    let n := fields o r (b::w)
    (2^paste n*c+2^r*(31-digit b w.head?)).testBit i=timingBit n c.testBit i := by
  dsimp only
  let n := fields o r (b::w)
  have h : r+5≤paste n := by unfold n;rw [offset a];omega
  have l : 31-digit b w.head?<32 := by omega
  rw [Nat.testBit_two_pow_mul_add _ (lowRoom _ _ _ h l),timingBit,second a]
  by_cases u : i<r
  · rw [if_pos (by omega),if_pos u,Nat.testBit_two_pow_mul,decide_eq_false (by omega)]
    rfl
  rw [if_neg u]
  by_cases v : i<r+5
  · rw [if_pos (by omega),Nat.testBit_two_pow_mul,decide_eq_true (by omega),Bool.true_and,
      invert _ _ _ (by omega)]
    by_cases e : i=r
    · rw [if_pos e,if_pos (by omega)]
    rw [if_neg e,if_neg (by omega : i-r≠0),if_pos v]
    exact congrArg Bool.not (by
      rw [←above a (b::w) (i-r),show r+(i-r)=i by omega])
  rw [if_neg (by omega : i≠r),if_neg v]
  split
  · rw [Nat.testBit_lt_two_pow (lowRoom _ _ _ (by omega) l)]
  rfl

theorem bits (z : Word) (j : Nat) (b : Bool) (w v : Word) (i : Nat) :
    (wait z j b w v).testBit i=
      timingBit (fields (order z.length) (origin z j) (b::w)) (count w v).testBit i := by
  rw [parts,intervalStart z j b w]
  exact pattern (padding z j) b w _ _

end Rule30.HeadBeacon
