import Rule30.CouplerStripeBridgeMixed

/-! Both strands together carry the entire sum in a distributed
time code. A per-tap index is used only by the mathematical decoder.
No codeword or runtime datum is supplied to the field. -/
namespace Rule30.WriteChain.Bridge
open Strip (stripe high low alternating)
open Halo (Start Rim Near Mark Span)
open Abacus
open Forge (focus)
open Rule30.Coupler
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

variable {s k : Nat}

theorem returns (h : Counter.start k≤s) : history (s+2^k) k=history s k := by
  cases k with
  | zero => simp [history]
  | succ k =>
    have r : Counter.ready k≤s := h
    have t := Nat.le_trans r (Nat.le_add_right s (2^k))
    rw [Nat.pow_succ,Nat.mul_two,←Nat.add_assoc,append,append,lowFixed t,
      lowFixed r,toggled t,toggled r,Bool.not_not]

theorem modulo (h : Counter.start k≤s) (v : Nat) :
    history (s+v) k=history (s+v%2^k) k := by
  have g (d q : Nat) : history (s+d+2^k*q) k=history (s+d) k := by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.mul_succ,←Nat.add_assoc,returns (k:=k) (by omega),ih]
  have e := g (v%2^k) (v/2^k)
  rwa [Nat.add_assoc,Nat.mod_add_div] at e

theorem recover {x : Row} {n a b : Nat} (h : Loaded x n a b) :
    choose (epoch n) (record (focus x b) (width n)) (width n)=(a+b)%modulus n := by
  have u := (bounds n).2.2
  rw [(atContact h).record (Nat.le_refl _),modulo u,modulus]
  exact decodePhase _ _ u (Nat.mod_lt _ (Nat.pow_pos (by decide)))

theorem choosePin (w : List Bool) (c : Bool) (h : Counter.ready k≤s)
    (l : w.length=k) :
    ∃v<2^(k+1), history (s+v) k=w ∧ RawCounter.target k (stamp (s+v) k)=c := by
  have p : Counter.start w.length≤s := by
    rw [l];exact Nat.le_trans (RawCounter.early k) h
  have e := encode w p
  rw [l] at e
  let v := choose s w k
  have u : v<2^k := range s w k
  have r : Counter.ready k≤s+v := Nat.le_trans h (Nat.le_add_right _ _)
  by_cases g : RawCounter.target k (stamp (s+v) k)=c
  · exact ⟨v,by rw [Nat.pow_succ];omega,e,g⟩
  refine ⟨v+2^k,by rw [Nat.pow_succ];omega,?_,?_⟩
  · rw [←Nat.add_assoc,lowFixed r]
    exact e
  rw [RawCounter.target,show stamp (s+(v+2^k)) k=stamp (s+v) k+2^k by
    unfold stamp;omega,(Counter.clock k).flip _
      (show Counter.ready k≤stamp (s+v) k by unfold stamp;omega)]
  exact (show ∀a b : Bool,a≠b → (!a)=b by decide) _ _ g

end Rule30.WriteChain.Bridge
