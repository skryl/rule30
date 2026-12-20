import Rule30.HiddenTileRelayPulse

/-!
A one-sided certificate for selected outputs on an open eastern
boundary. A high at the top of a prefix permits a one-cell loss
instead of two. Otherwise split on one more unknown eastern bit.
-/
namespace Rule30.HiddenFollow.Forced
open HiddenTile HiddenTile.Relay
open Ruler (frame)

variable {x : Row} {j : Int} {k p : Nat}

theorem protectedTop (h : Strip x j k p) (e : p.testBit (k-1)=true) :
    Strip (frame x 1) j (k-1) (tick p) := by
  intro i l
  rw [advance,Ruler.origin,tick_bit,h i (by omega),show j+↑i+1=j+↑(i+1) by omega,
    h (i+1) (by omega)]
  by_cases a : i+1=k-1
  · rw [a,e,localRule,localRule,Bool.true_or,Bool.true_or]
  rw [show j+↑i+2=j+↑(i+2) by omega,h (i+2) (by omega)]

/-- A pair gives a prefix length and its low bits. -/
abbrev Band := List (Nat × Nat)
abbrev Chart := Nat → Band

def On (v : Band) (x : Row) (j : Int) := ∃ r ∈ v, Strip x j r.1 r.2

def fits (v : Band) (n p : Nat) :=
  v.any fun r => decide (r.1≤n ∧ p%2^r.1=r.2)

def next (v : Band) (n p : Nat) :=
  if p.testBit (n-1) then fits v (n-1) (tick p)
  else fits v (n-1) (tick (p%2^n)) && fits v n (tick (2^n+p%2^n))

def checked (c : Chart) (t : Nat) :=
  (c t).all fun r => next (c (t+1)) r.1 r.2

theorem enter {v : Band} (h : Strip x j k p) (f : fits v k p=true) : On v x j := by
  obtain ⟨r,l,e⟩ := List.any_eq_true.mp f
  have d := of_decide_eq_true e
  exact ⟨r,l,h.trim d.1 d.2⟩

theorem advance {v : Band} (h : Strip x j k p) (f : next v k p=true) :
    On v (frame x 1) j := by
  rw [next] at f
  split at f
  · exact enter (protectedTop h (by assumption)) f
  rw [Bool.and_eq_true] at f
  rcases h.branch with a|a
  · have z := evolve a 1
    rw [show k+1-2*1=k-1 by omega] at z
    exact enter z f.1
  have z : (2^k+p%2^k).testBit (k+1-1)=true := by
    rw [Nat.add_sub_cancel,Nat.testBit_two_pow_add_eq,
      Nat.testBit_lt_two_pow (Nat.mod_lt _ (Nat.two_pow_pos k))]
    rfl
  exact enter (protectedTop a z) f.2

theorem track {c : Chart} {n : Nat} (h : On (c 0) x j)
    (ok : ∀ i : Fin n, checked c i.val=true) (t : Nat) (l : t≤n) :
    On (c t) (frame x t) j := by
  induction t with
  | zero => rw [Ruler.origin];exact h
  | succ t ih =>
    obtain ⟨r,m,w⟩ := ih (by omega)
    rw [Ruler.add]
    exact advance w (List.all_eq_true.mp (ok ⟨t,l⟩) r m)

def has (v : Band) (i : Nat) (b : Bool) :=
  v.all fun r => decide (i<r.1 ∧ r.2.testBit i=b)

theorem read {v : Band} {i : Nat} {b : Bool} (h : On v x j) (u : has v i b=true) :
    x (j+↑i)=b := by
  obtain ⟨r,m,w⟩ := h
  have d := of_decide_eq_true (List.all_eq_true.mp u r m)
  exact (w i d.1).trans d.2

end Rule30.HiddenFollow.Forced
