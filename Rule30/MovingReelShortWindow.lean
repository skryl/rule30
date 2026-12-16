import Rule30.MovingReelShortTrace

/-! A literal eleven-tick word occurs only around the missing high. -/
namespace Rule30.MovingReel
namespace Retry
namespace Short
open ForwardLoom.Braid.Bell110Dock.Cert
open ForwardLoom.Braid.Bell110Dock.Cert renaming control → programRow
open Routing (Op)
open Routing.Op (LeftEq readied)
open Packet (Has agree evolve)
open CyclicScan HiddenTile HiddenTile.Holly.Home
open Two.Feedback.Control

open Plan.Packed (ones)
open Rotor.Front.Pair.Compass (stock bit)

def key := 1285
def Matches (f : Nat → Bool) (t : Nat) := ∀ j : Fin 11,f (t+j.val)=key.testBit j.val
def hit (x : Row) := Matches (fun t => run x t (-948))

def mismatch (n z : Nat) : Nat → Nat
  | 0 => 0
  | j+1 => mismatch n z j ||| ((z>>>j) ^^^ (if key.testBit j then ones n else 0))

def clear (n z : Nat) := agree n (mismatch n z 11) (ones n)

theorem avoids {n z t : Nat} (g : clear n z=true) (l : t<n) : ¬ Matches z.testBit t := by
  intro h
  have a (i : Nat) (u : i≤11) : (mismatch n z i).testBit t=false := by
    induction i with
    | zero => simp [mismatch]
    | succ i ih =>
      have k := h ⟨i,by omega⟩
      change z.testBit (t+i)=key.testBit i at k
      rw [mismatch,Nat.testBit_or,ih (by omega),Nat.testBit_xor,Nat.testBit_shiftRight,
        Nat.add_comm i,k]
      split <;> simp [*,l]
  have b := congrArg (fun x : Nat => x.testBit t) (beq_iff_eq.mp g)
  simp [Nat.testBit_and,l,a 11 (by decide)] at b

theorem free : clear 2778 seam=true ∧ clear 1144 start=true ∧ clear 2140 early=true :=
  by decide +kernel

theorem empty (f : Nat → Bool) (t : Nat) (h : Matches f t) {z n r : Nat}
    (a : clear n z=true) (b : r<n) (g : ∀j : Nat,j<11 → f (t+j)=z.testBit (r+j)) :
    False := avoids a b (fun i => (g i.val i.isLt).symm.trans (h i))

def plain (t : Nat) := Rotor.Front.Pair.Compass.stock (66+t) (-85-↑t)

theorem absent (t : Nat) : ¬Matches plain t := by
  have z : ∀j : Fin 101,¬Matches plain j.val := by unfold Matches;decide +kernel
  intro h
  apply z ⟨t%101,by omega⟩
  intro j
  have p : plain (t%101+j.val)=plain (t+j.val) := by
    unfold plain Rotor.Front.Pair.Compass.stock
    exact Rotor.Front.Pair.Compass.bit.same (by omega)
  exact p.trans (h j)

theorem unique (i : Holly.Phase) (t : Nat) :
    Matches (Nine.beat i) t ↔ i=0 ∧ t=482 := by
  constructor
  · intro h
    have q : i=0 ∧ t≤486 ∧ 486≤t+10 := by
      apply Decidable.byContradiction
      intro e
      apply absent t
      intro j
      have a := h j
      rw [Nine.beat,if_neg (by intro g;exact e ⟨g.1,by omega,by omega⟩)] at a
      exact a
    obtain ⟨rfl,b,c⟩ := q
    have z : ∀j : Fin 11,Matches (Nine.beat 0) (476+j.val) → 476+j.val=482 := by
      unfold Matches;decide +kernel
    have r := z ⟨t-476,by omega⟩
    dsimp only at r
    rw [Nat.add_sub_of_le (by omega)] at r
    exact ⟨rfl,r h⟩
  rintro ⟨rfl,rfl⟩
  unfold Matches;decide +kernel

theorem fieldClear (s : Int) : ¬Matches (fun j => field (s+5*↑j) (-948)) 0 := by
  have e : ∀p : Fin 14, ¬Matches (fun j => field (↑p.val+5*↑j) (-948)) 0 :=
    by unfold Matches;decide +kernel
  intro h
  apply e ⟨(s%14).toNat,by omega⟩
  intro i
  have a : field (↑(s%14).toNat+5*↑(0+i.val:Nat)) (-948)=field (s+5*↑(0+i.val:Nat)) (-948) := by
    rw [field,field];congr 2;omega
  exact a.trans (h i)

end Short
end Retry
end Rule30.MovingReel
