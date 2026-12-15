import Rule30.WatchHeadGaugeCone

/-! The ray at which to look is fixed by the clock alone. On the
physical lattice read nine adjacent sites at slope −573/1351.
No prior observations or program data enter this test. -/
namespace Rule30.HeadGauge
open Packet Plan.Packed Ruler HeadChip

def line (t : Nat) : Int := -↑((1924*t+14430)/1351:Nat)
def point (t : Nat) : Int := -4-↑((573*t+14430)/1351:Nat)
def height (j : Int) (t : Nat) : Int := 1351*j+1924*t+14430

def lit (x : Row) (t : Nat) := Has x (line t-4) 9 429
def lamp (x : Row) (t : Nat) := Has (run x t) (point t) 9 429

def Quiet (x : Row) (t n : Nat) := ∀ v<n,¬lit (frame x v) (t+v)

variable {x : Row} {j : Int} {t n m : Nat} {s : Tape} {q : Bool}

theorem physical (x : Row) (t : Nat) : lit (frame x t) t ↔ lamp x t := by
  unfold lit lamp Has frame
  simp only [show ∀ i : Nat,line t-4+↑i+t=point t+↑i by
    intro i;unfold line point;omega]

theorem originHeight : height 0 0=14430 := by decide

theorem quietJoin (a : Quiet x t n) (b : Quiet (frame x n) (t+n) m) :
    Quiet x t (n+m) := by
  intro v l
  by_cases e : v<n
  · exact a v e
  rw [show v=n+(v-n) by omega,add,←Nat.add_assoc]
  exact b _ (by omega)

theorem shadow (h : Live x j q s) (a : 9457≤height j t) :
    Quiet x t ((s 0).duration q) := by
  intro v l b
  by_cases m : line (t+v)-4<j-↑(s 0).width-8
  · have e : Has (frame x v) (line (t+v)-4) 8 173 :=
      Has.replace b (by decide) (by decide +kernel)
    exact (h.fresh (Nat.le_of_lt l)).dark (by omega) e
  let i := (line (t+v)-4-(j-↑(s 0).width-8)).toNat
  have r : i<starts (s 0).width (0+v) := by
    unfold i starts
    unfold line height at *
    omega
  apply cone h v l i r
  rw [show j-↑(s 0).width-8+↑i=line (t+v)-4 by unfold i;omega]
  exact b

theorem bright (h : Live x j true s) (a : height j t=0) : lit x t := by
  have u : line t=j := by unfold height line at *;omega
  have w : Has x (j-8) (8+5) (join 1 8 (front 8) (marker true)) :=
    (trim h.2).append (by rw [show j-8+↑(8:Nat)=j by omega];exact h.1)
  have r : Has x (line t-4) 9 (join 1 8 (front 8) (marker true) >>> 4) := by
    intro k l
    rw [Nat.testBit_shiftRight,w _ (by omega)]
    congr 1
    omega
  exact r.replace (Nat.le_refl _) (by decide +kernel)

theorem movingOff (u : Job) (h : Live x j q (u.build s)) (g : 14430≤height j t) :
    Quiet x t (cost (u.act q)) := by
  unfold Job.build at h
  have a := shadow h (t:=t) (by omega)
  have b : Quiet (frame x 170) (t+170) 170 :=
    shadow (j:=j-243) h.pop (by unfold height at *;omega)
  have c : Quiet (frame (frame x 170) 170) (t+170+170) 170 :=
    shadow (j:=j-243-243) h.pop.pop (by unfold height at *;omega)
  have d := shadow (execute u h) (t:=t+510) (by unfold height at *;omega)
  rw [show cost (u.act q)=170+(170+(170+Card.pace.duration (u.act q))) by
    cases u.act q <;> rfl]
  apply quietJoin a
  apply quietJoin b
  apply quietJoin c
  rw [←add,←add,show t+170+170+170=t+510 by omega]
  exact d

end Rule30.HeadGauge
