import Rule30.WatchHeadChipGuard

/-! A clocked moving observer. Its eight adjacent sites are read at
every tick, with a fixed slope and no reference to the program,
the reported data or earlier observations. -/
namespace Rule30.HeadChip
open Packet Plan.Packed Ruler
open HeadLift (Rail Quiet)

/-- Anchor ray. The physical anchor lies at −256−⌊37t/79⌋. -/
def anchor (t : Nat) : Int := -256-↑(37*t/79:Nat)-↑t

def gap (j : Int) (t : Nat) := j-anchor t

def seen (x : Row) (t : Nat) := Has x (anchor t-4) 8 173

def report (x : Row) (t : Nat) := Has (run x t) (-260-↑(37*t/79:Nat)) 8 173

def Dark (x : Row) (t n : Nat) := ∀ u<n,¬seen (frame x u) (t+u)

variable {x : Row} {j : Int} {q : Bool} {s : Tape} {t n m : Nat}

theorem sight : seen (frame x t) t ↔ report x t := by
  unfold seen Has report Has frame anchor
  simp only [show ∀ i : Nat,-256-↑(37*t/79:Nat)-(t:Int)-4+↑i+t=
    -260-↑(37*t/79:Nat)+↑i by intro;omega]

theorem Dark.join (a : Dark x t n) (b : Dark (frame x n) (t+n) m) :
    Dark x t (n+m) := by
  intro u l
  by_cases e : u<n
  · exact a u e
  rw [show u=n+(u-n) by omega,add,←Nat.add_assoc]
  exact b _ (by omega)

theorem Live.shield (h : Live x j q s) (g : 256≤gap j t) :
    Dark x t ((s 0).duration q) := by
  intro u l
  apply (h.fresh (Nat.le_of_lt l)).dark
  have w := (s 0).widths
  unfold gap anchor at *
  omega

theorem Live.coincide (h : Live x j true (put .pace s)) (g : gap j t=0) :
    seen x t := by
  have a : Has x (j-233) 233 (Card.pace.field 8) := h.2.top
  have b : Has x (j-233) (233+5) (join 1 233 (Card.pace.field 8) (marker true)) :=
    a.append (by rw [show j-233+↑(233:Nat)=j by omega];exact h.1)
  have p : Has x (anchor t-4) 8 (join 1 233 (Card.pace.field 8) (marker true) >>> 229) := by
    intro i l
    rw [Nat.testBit_shiftRight,b _ (by omega)]
    congr 1
    unfold gap at g
    omega
  exact p.replace (Nat.le_refl _) (by decide +kernel)

theorem opGap (j : Int) (t : Nat) :
    gap j t + 6 ≤ gap (j-243) (t+170) := by unfold gap anchor;omega

theorem fastGap (j : Int) (t : Nat) :
    gap (j-233) (t+158)=gap j t-1 := by unfold gap anchor;omega

theorem slowGap (j : Int) (t : Nat) :
    gap j t+21≤gap (j-233) (t+173) := by unfold gap anchor;omega

theorem opOff {m : Mode} {d : Bool} (h : Live x j q (put (.op m d) s))
    (g : 256≤gap j t) :
    Dark x t 170 ∧ 256≤gap (j-243) (t+170) :=
  ⟨h.shield g,by have := opGap j t;omega⟩

theorem clockGap (b : Bool) (j : Int) (t : Nat) :
    gap j t + 17 ≤ gap (j-962) (t+cost b) := by
  cases b <;> simp only [cost,Bool.false_eq_true,↓reduceIte,gap,anchor] <;> omega

theorem programOff (u : Job) (h : Live x j q (u.build s)) (g : 256≤gap j t) :
    Dark x t (cost (u.act q)) := by
  unfold Job.build at h
  have a := opOff h g
  have b := opOff h.pop a.2
  have c := opOff h.pop.pop b.2
  have d := (execute u h).shield (t:=t+510) (by
    rw [show j-729=j-243-243-243 by omega,show t+510=t+170+170+170 by omega]
    exact c.2)
  rw [show cost (u.act q)=170+(170+(170+Card.pace.duration (u.act q))) by
    cases u.act q <;> rfl]
  apply a.1.join
  apply b.1.join
  apply c.1.join
  rw [←add,←add,show t+170+170+170=t+510 by omega]
  exact d

end Rule30.HeadChip
