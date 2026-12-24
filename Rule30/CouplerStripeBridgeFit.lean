import Rule30.CouplerStripeBridgeHistory

/-! At a fixed reference phase, all k-bit strand histories occur
exactly once over the next 2^k input choices. This is an existence
and decoding argument, never a change to the running field. -/
namespace Rule30.WriteChain.Bridge
open Strip (stripe high low alternating)
open Halo (Start Rim Near Mark Span)
open Abacus
open Forge (focus)
open Rule30.Coupler
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

def choose (s : Nat) (w : List Bool) : Nat → Nat
  | 0 => 0
  | k+1 =>
    let d := choose s w k
    if written (s+d) k=w[k]?.getD false then d else d+2^k

theorem range (s : Nat) (w : List Bool) (k : Nat) : choose s w k<2^k := by
  induction k with
  | zero => simp [choose]
  | succ k ih =>
    rw [choose,Nat.pow_succ]
    split <;> omega

variable {s : Nat}

private theorem solves (s : Nat) (w : List Bool) (k : Nat) (h : Counter.start k≤s)
    (i : Nat) (l : i<k) :
    written (s+choose s w k) i=w[i]?.getD false := by
  induction k with
  | zero => omega
  | succ k ih =>
    have r : Counter.ready k≤s := h
    rw [choose]
    by_cases e : i=k
    · subst i
      split
      · assumption
      rename_i g
      rw [←Nat.add_assoc,toggled (by omega)]
      exact (show ∀a b : Bool,a≠b → (!a)=b by decide) _ _ g
    have p := ih (Nat.le_trans (RawCounter.early k) r) (by omega)
    split
    · exact p
    rw [←Nat.add_assoc,preserved (k:=k) (by omega) (by omega),p]

theorem encode (w : List Bool) (h : Counter.start w.length≤s) :
    history (s+choose s w w.length) w.length=w := by
  apply List.ext_getElem
  · simp
  intro i _ l
  have e := solves s w _ h i l
  rw [List.getElem?_eq_getElem l] at e
  simpa only [history,List.getElem_ofFn,Option.getD_some] using e

private theorem solveUnique (s : Nat) (w : List Bool) (k : Nat) (h : Counter.start k≤s)
    (d : Nat) (g : d<2^k)
    (a : ∀i<k,written (s+d) i=w[i]?.getD false) : d=choose s w k := by
  induction k generalizing d with
  | zero => simp [choose] at g ⊢;omega
  | succ k ih =>
    have r : Counter.ready k≤s := h
    have low := Nat.le_trans (RawCounter.early k) r
    have p := a k (by omega)
    rw [Nat.pow_succ] at g
    rw [choose]
    by_cases e : d<2^k
    · have y := ih low d e (fun i l => a i (by omega))
      rw [←y,if_pos p]
    let b := d-2^k
    have u : b+2^k=d := by dsimp [b];omega
    have v (i : Nat) (l : i<k) : written (s+b) i=w[i]?.getD false := by
      rw [←preserved (k:=k) (by omega) l,Nat.add_assoc,u]
      exact a _ (by omega)
    have f := ih low b (by omega) v
    have z : written (s+b) k≠w[k]?.getD false := by
      rw [←u,←Nat.add_assoc,toggled (by omega)] at p
      rw [←p]
      simp
    rw [←f,if_neg z,u]

theorem decodePhase (k d : Nat) (h : Counter.start k≤s) (l : d<2^k) :
    choose s (history (s+d) k) k=d := by
  symm
  apply solveUnique _ _ _ h _ l
  intro i e
  rw [List.getElem?_eq_getElem (by rw [length];exact e)]
  simp only [history,List.getElem_ofFn,Option.getD_some]

end Rule30.WriteChain.Bridge
