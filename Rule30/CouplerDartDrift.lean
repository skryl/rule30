import Rule30.CouplerDartRibbon

/-! Localized motion up to the first incoming disturbance, with arbitrary
western data. Cleared eastern half-lines give indefinitely long motion. -/
namespace Rule30.Coupler.FixedPair
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Queue.Binary (age parse Move)
open Queue.Tower.Sentry.Canal
open Copper
open Copper.Dart (Ray Socket distance lane Ready flight placement sample latency)
open Duo (active negative)
open Ruler (frame)
open Repetition

namespace Ribbon

def East (x y : Row) (l : Int) := ∀i>l, x i=y i

def Twin (x y : Row) (l : Int) (e r : Bool) :=
  Held x l e r false ∧ Held y l e r true ∧ West x y (endSite l e) ∧ East x y l

def span (e r : Bool) : Int := if r then 1+↑e.toNat else 0

variable {x y : Row} {l : Int} {e r : Bool}

theorem Twin.difference (h : Twin x y l e r) (i : Int) :
    x i≠y i ↔ l-span e r≤i ∧ i≤l := by
  by_cases a : i=l
  · rw [a,h.1.1,h.2.1.1]
    unfold span
    split <;> simp <;> omega
  by_cases v : i=l-1
  · rw [v,h.1.2.1,h.2.1.2.1]
    cases r <;> cases e <;> simp [one,span] <;> omega
  by_cases w : i=l-2
  · rw [w,h.1.2.2.1,h.2.1.2.2.1]
    cases r <;> cases e <;> simp [two,span] <;> omega
  by_cases u : l<i
  · rw [h.2.2.2 i u];simp;omega
  rw [h.2.2.1 i (by cases e <;> simp [endSite] <;> omega)]
  simp
  cases e <;> cases r <;> simp [span] <;> omega

theorem East.later (w : East x y l) (t : Nat) : East (run x t) (run y t) (l+↑t) := by
  intro i hi
  exact light_cone (fun j a _ => w j (by omega))

theorem East.clear (w : East x y l) (h : Clear x l) : Clear y l := by
  rw [Clear,←w _ (by omega),←w _ (by omega)]
  exact h

theorem Twin.step (h : Twin x y l e r) (g : Clear x l) :
    Twin (Rule30.step x) (Rule30.step y) (l+1) e (!r) := by
  have q := h.2.2.2
  refine ⟨advance h.1 g,advance h.2.1 (q.clear g),?_,q.later 1⟩
  rw [show endSite (l+1) e=endSite l e+1 by unfold endSite;omega]
  exact forward h.1 h.2.1 h.2.2.1

theorem prior (h : Twin (step x) (step y) (l+1) e (!r)) (g : Clear x l)
    (m : East x y l) : Twin x y l e r := by
  have a := retreat h.1 g
  have b := retreat h.2.1 (m.clear g)
  refine ⟨a,b,backward a b ?_,m⟩
  rw [show endSite l e+1=endSite (l+1) e by unfold endSite;omega]
  exact h.2.2.1

def cycle (r : Bool) (n : Nat) := r ^^ decide (n%2=1)

theorem cycle_step (r : Bool) (n : Nat) : cycle r (n+1)=(!cycle r n) := by
  by_cases g : n%2=1
  · simp [cycle,g,show (n+1)%2≠1 by omega]
  simp [cycle,g,show (n+1)%2=1 by omega]

theorem Twin.until (h : Twin x y l e r) (t : Nat)
    (g : ∀i<t, Clear (run x i) (l+↑i)) :
    Twin (run x t) (run y t) (l+↑t) e (cycle r t) := by
  induction t with
  | zero => simpa [cycle,run] using h
  | succ t ih =>
    rw [run,run,Int.natCast_succ,←Int.add_assoc,cycle_step]
    exact (ih (fun i u => g i (by omega))).step (g _ (by omega))

theorem Twin.forever (h : Twin x y l e r) (z : ∀i>l,x i=false) (t : Nat) :
    Twin (run x t) (run y t) (l+↑t) e (cycle r t) := by
  have empty (u : Nat) (i : Int) (hi : l+↑u<i) : run x u i=false := by
    induction u generalizing i with
    | zero => exact z _ (by omega)
    | succ u ih =>
      rw [run,Rule30.step,ih _ (by omega),ih _ (by omega),ih _ (by omega)];rfl
  apply h.until
  intro i _
  exact ⟨empty _ _ (by omega),empty _ _ (by omega)⟩

end Ribbon
end Rule30.Coupler.FixedPair
