import Rule30.PentaFoldNet

/-! Stationary alarm for the finite-state hybrid. Rule 30 alone
would require implementing the auxiliary layers internally. -/
namespace Rule30.Penta.Slant.Difference.Input.Fold
open Tern (Label Covers ticks)
open Counter (Program)
open DoubleRelay.Bobbin
set_option Elab.async false
set_option maxRecDepth 4096

theorem change {g : Arc} (v : Valid g) (x y : Film) (j : Nat) :
    wire g x (39*target g j) (endPin (target g j))≠
      wire g y (39*target g j) (endPin (target g j)) ↔
    x (g.line.send j) (g.line.source j)≠y (g.line.send j) (g.line.source j) := by
  rw [reaches v,reaches v];rfl

variable {Q : Type} [DecidableEq Q] (p : Program Q) (S : List (Label Q)) (s : Two.Config Q)

def reports := Tern.flag p S (Tern.play p S s)

theorem literalReport (h : Covers S) (j : Nat) :
    (net p S s ((Lab.route p S).send j)).source.data ((Lab.route p S).source j)=
      reports p S s j := by
  rw [data _ _ _ h]
  exact Lab.raw (Tern.actual _ _ _) _

theorem straight : Rail.Taps (Lab.route p S) (reports p S s) (returns p S s) := by
  have v := Rail.noLoss (l:=Lab.route p S) (ideal p S s) (Lab.within p S)
  have e : Rail.read (Lab.route p S) (ideal p S s)=reports p S s := by
    funext j;exact Lab.raw (Tern.actual _ _ _) _
  rwa [e] at v

theorem follows (h : Covers S) (j : Nat) :
    (net p S s (Rail.arrive (Lab.route p S) j)).last 0=reports p S s j := by
  simp only [track _ _ _ h]
  have e := (straight p S s).finish j
  unfold Rail.arrivals at e
  exact e

theorem first (h : Covers S) {j : Nat} (f : firstHigh (reports p S s) j) :
    firstEnd (board p S s) (Rail.arrive (Lab.route p S) j+1224) := by
  rw [equalsRing _ _ _ h]
  exact (straight p S s).time f

theorem still (h : Covers S) (e : ¬alarm (board p S s)) (t : Nat) :
    board p S s t=ground t := by
  rw [equalsRing _ _ _ h] at e ⊢
  have q := straight p S s
  exact q.normal (mt q.exact.mpr e) t

theorem correct (h : Covers S) :
    alarm (board p S s) ↔ Halts (Two.step p) (Two.stopped p) s :=
  (halt p S s h).trans (Triad.correct p s)

def fixed (q : Two.CM.Table) (σ : Two.CM.State) :=
  board Universal.program (Tern.alphabet Universal.size) (Triad.instanceFor q σ)

theorem universal (q : Two.CM.Table) (σ : Two.CM.State) :
    alarm (fixed q σ) ↔ Two.CM.Terminates q σ :=
  (halt _ _ _ (Tern.all Universal.size)).trans (Triad.universal q σ)

theorem silent (q : Two.CM.Table) (σ : Two.CM.State) (e : ¬Two.CM.Terminates q σ)
    (t : Nat) : fixed q σ t=ground t :=
  still Universal.program _ _ (Tern.all Universal.size) (mt (universal q σ).mp e) t

theorem firstReport (q : Two.CM.Table) (σ : Two.CM.State) {j : Nat}
    (f : firstHigh (Tern.signal q σ) j) :
    firstEnd (fixed q σ) (Rail.arrive link j+1224) :=
  first Universal.program _ (Triad.instanceFor q σ) (Tern.all Universal.size) f

end Rule30.Penta.Slant.Difference.Input.Fold
