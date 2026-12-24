import Rule30.CouplerStripeBridgeFit

/-! The value already on the strand at crossing k is a Boolean
function of the previous k strand results. Its truth table has
odd parity at every depth. -/
namespace Rule30.WriteChain.Bridge
open Strip (stripe high low alternating)
open Halo (Start Rim Near Mark Span)
open Abacus
open Forge (focus)
open Rule30.Coupler
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open RawCounter (parity mixed)

def gate (s k : Nat) (w : List Bool) :=
  RawCounter.source k (stamp (s+choose s w k) k)

variable {s k : Nat}

theorem readGate (h : Counter.ready k≤s) (v : Nat) :
    gate s k (history (s+v) k)=RawCounter.source k (stamp (s+v) k) := by
  let d := v%2^k
  let q := v/2^k
  have e : s+d+2^k*q=s+v := by rw [Nat.add_assoc,Nat.mod_add_div]
  have a := historyCycle (Nat.le_trans h (Nat.le_add_right s d)) q
  rw [e] at a
  have p : Counter.ready k≤stamp (s+d) k := by unfold stamp;omega
  have j := ((Counter.clock k).prior.later p).times q
  rw [gate,a,decodePhase _ _ (Nat.le_trans (RawCounter.early k) h)
      (Nat.mod_lt _ (Nat.pow_pos (by decide))),RawCounter.source,RawCounter.source,
    show stamp (s+v) k=stamp (s+d) k+2^k*q by unfold stamp;omega]
  exact (j _ (by omega)).symm

theorem enumerate (s k : Nat) (h : Counter.start k≤s) (f : List Bool → Bool) :
    parity (fun i => f (history (s+i) k)) (2^k)=mixed k f := by
  induction k generalizing f with
  | zero => simp [history,RawCounter.mixed,RawCounter.parity]
  | succ k ih =>
    have r : Counter.ready k≤s := h
    have p := Nat.le_trans (RawCounter.early k) r
    rw [Nat.pow_succ,Nat.mul_two,RawCounter.parity_add,RawCounter.parity_pair,
      RawCounter.mixed,←ih p]
    congr 1
    funext i
    rw [show s+(2^k+i)=s+i+2^k by omega,append,append,
      lowFixed (Nat.le_trans r (Nat.le_add_right _ _)),
      toggled (Nat.le_trans r (Nat.le_add_right _ _))]
    cases written (s+i) k <;> simp [Bool.xor_comm]

theorem odd (h : Counter.ready k≤s) : mixed k (gate s k)=true := by
  have q : Counter.ready k≤stamp s k := by unfold stamp;omega
  rw [←enumerate s _ (Nat.le_trans (RawCounter.early k) h)]
  have e (i : Nat) : gate s k (history (s+i) k)=
      RawCounter.gate (Counter.snapshot (stamp s k+i) k) := by
    rw [readGate h,RawCounter.reads _ _ (by omega),
      show stamp (s+i) k=stamp s k+i by unfold stamp;omega]
  simp only [e]
  exact (RawCounter.enumerate k (stamp s k) (Nat.le_trans (RawCounter.early k) q)
    RawCounter.gate).trans (RawCounter.full _)

end Rule30.WriteChain.Bridge
