import Rule30.MovingReelNineRun

/-!
At the end of either timing history the lower sites follow the
specified continuation for 22 ticks. This includes a single edit
at the pin on any of the three consecutive sample dates.
-/
namespace Rule30.MovingReel.Nine
open Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race
open Rotor.Front.Pair.Compass.Queue.Flare (bit)
open Cancel.Feedback.Cascade (Low Stamp mask)
open Horn (Open Live)
open Gauge (base)

variable {z y : Row} {k t : Nat} {j : Int}

theorem plain (a : Open y) (l : -17+↑k<j) : run y k j=run base k j :=
  light_cone (fun _ h _=>a.top (by omega))

theorem ahead (f : Live z y) (a : Open y) (l : -17+↑k<j) (r : j<6) :
    run z k j=run y k j := by
  rcases f with g|g
  · rw [g]
  have p : run z k j=run (mask 314 z) k j := by
    apply light_cone
    intro i h _
    rw [mask]
    split
    · rw [g.1 _ (by omega),a.top (by omega)];rfl
    rfl
  rw [p,plain a l,Gauge.phase,(Stamp.after g.2 _).1 _ r]
  exact Rotor.Front.Pair.Compass.Queue.Flare.same (by unfold Cancel.color;omega)

theorem agreement (f : Live z y) (a : Open y) (h : k≤22) :
    Low (run z k) (run y k) := by
  intro j r
  induction k generalizing j with
  | zero => exact f.low _ r
  | succ k ih =>
    by_cases l : -17+↑(k+1:Nat)<j
    · exact ahead f a l r
    rw [run,run,step,step,ih (by omega) _ (by omega),ih (by omega) _ r]
    by_cases p : j+1<6
    · rw [ih (by omega) _ p]
    have c : run y k j=true := by
      rw [show j=5 by omega,show k=21 by omega,plain a (by decide),Gauge.phase]
      decide +kernel
    rw [localRule,localRule,c,Bool.true_or,Bool.true_or]

def edit (z : Row) (t : Nat) := Sieve.flip (run z t) (-17)

theorem away (z : Row) (t : Nat) (d : -17+↑k<j) :
    run (edit z t) k j=run z (t+k) j := by
  rw [run_add]
  apply light_cone
  intro i h _
  rw [edit,Sieve.flip,Rotor.Front.Pair.Compass.Growth.replace,if_neg (by omega)]

theorem altered (f : Live z y) (a : Open y) (h : t+k≤22) :
    Low (run (edit z t) k) (run (edit y t) k) := by
  intro j r
  induction k generalizing j with
  | zero =>
    have q := agreement f a (k:=t) (by omega)
    rw [run,run,edit,edit,Sieve.flip,Sieve.flip,Rotor.Front.Pair.Compass.Growth.replace,
      Rotor.Front.Pair.Compass.Growth.replace,q _ (by decide),q _ r]
  | succ k ih =>
    by_cases l : -17+↑(k+1:Nat)<j
    · rw [away z _ l,away y _ l,agreement f a h _ r]
    rw [run,run,step,step,ih (by omega) _ (by omega),ih (by omega) _ r]
    by_cases p : j+1<6
    · rw [ih (by omega) _ p]
    have c : run (edit y t) k j=true := by
      rw [show j=5 by omega,away y _ (by omega),show t+k=21 by omega,
        plain a (by decide),Gauge.phase]
      decide +kernel
    rw [localRule,localRule,c,Bool.true_or,Bool.true_or]

end Rule30.MovingReel.Nine
