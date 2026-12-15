import Rule30.DoubleTapeProbeSweepReader

/-! Rule 30 carries an exact spatial blank test in a temporal run
of zeros at a single ray. A streak of n+1 ticks is equivalent to
a blank interval of 2n+1 sites starting at that ray. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Counter.Drive.Octet.Mirror.Duo.Beam
open Sweep
set_option Elab.async false

open Ruler

theorem streak (x : Row) (j : Int) (n : Nat) :
    (∀ t≤n, frame x t j=false) ↔ (∀ i≤2*n, x (j+↑(i : Nat))=false) := by
  induction n generalizing x with
  | zero => simp [Ruler.origin]
  | succ n ih =>
    constructor
    · intro a
      have b := (ih x).mp (fun t l => a t (by omega))
      have d := (ih (frame x 1)).mp (fun t l => by rw [←add];exact a _ (by omega))
      have u := d (2*n) (Nat.le_refl _)
      rw [Rotor.tick,b _ (Nat.le_refl _)] at u
      have l : x (j+↑(2*n)+1)=false ∧ x (j+↑(2*n)+2)=false := by
        simpa using u
      intro i hi
      by_cases f : i≤2*n
      · exact b i f
      by_cases q : i=2*n+1
      · rw [show j+↑i=j+↑(2*n)+1 by omega];exact l.1
      rw [show j+↑i=j+↑(2*n)+2 by omega];exact l.2
    intro a t l
    cases t with
    | zero => simpa [Ruler.origin] using a 0 (by omega)
    | succ t =>
      rw [Nat.add_comm,add]
      refine (ih _).mpr ?_ t (by omega)
      intro i r
      rw [Rotor.tick,show j+↑i+1=j+↑(i+1) by omega,
        show j+↑i+2=j+↑(i+2) by omega,a i (by omega),a (i+1) (by omega),
        a (i+2) (by omega)]
      rfl

def zeros (f : Nat → Bool) : Nat → Bool
  | 0 => !f 0
  | n+1 => zeros f n && !f (n+1)

theorem zeros.correct (f : Nat → Bool) (n : Nat) :
    zeros f n=true ↔ ∀ i≤n, f i=false := by
  induction n with
  | zero => simp [zeros]
  | succ n ih =>
    rw [zeros,Bool.and_eq_true,Bool.not_eq_true',ih]
    refine ⟨fun ⟨a,b⟩ i l => ?_,fun g => ⟨fun i l => g i (by omega),g _ (Nat.le_refl _)⟩⟩
    by_cases e : i=n+1
    · rw [e,b]
    exact a _ (by omega)

def address (k : Nat) := depth (init true) k

theorem address.stable (t k : Nat) : depth (start t) k=address k := by
  have r := (init.valid true).stable t k
  unfold tap ray at r
  unfold start address
  omega

theorem address.less (k : Nat) : address k<256*radix (k+1) :=
  depth.bound ⟨0,(advance.zero _).symm⟩ (Nat.lt_succ_self _)

theorem address.mono {k l : Nat} (h : k≤l) : address k≤address l := by
  by_cases e : k=l
  · rw [e];exact Nat.le_refl _
  have r := (init.valid true).rays.earlier (show k<l by omega)
  unfold tap ray at r
  unfold address
  omega

theorem phase (t k : Nat) : test (start t) k=true ↔ t%radix k=0 := by
  have a := init.valid true
  rw [start,a.clock,(a.immediate _).mp (init.test ..)]

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Counter.Drive.Octet.Mirror.Duo.Beam
