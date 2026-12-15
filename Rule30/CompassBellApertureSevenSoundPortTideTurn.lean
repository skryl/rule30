import Rule30.CompassBellApertureSevenSoundPortChorus

/-!
One stationary receiver for either outcome, with a common 13-tick
phase. The high input breaks the first return. The ordinary input
turns cleanly three cycles later, on exactly the same four sites.
An auxiliary 13-clock 53 sites west of the panel excludes all
intermediate reports during this trial.
-/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Port.Tide
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry
open Chorus (panel West Report Turns)

def beatAt (t : Nat) := Canal.clock (1+t)
def lost (t : Nat) := if t=13 then !(beatAt t) else beatAt t

def Pulse (x : Row) (q : Int) :=
  Chorus.Report x q ∧ ∀u<14,run x u (q-69)=lost u

def Heard (x : Row) (q : Int) :=
  ∃s≤52,Pulse (run x s) q

structure High (x : Row) (q : Int) : Prop where
  strip : West x q
  start : x q=true
  clock : ∀u<14,run x u (q-69)=lost u

structure Low (x : Row) (q : Int) : Prop where
  strip : West (run x 39) q
  start : x q=false
  quiet : run x 39 q=false
  clock : ∀u,14≤u → u≤65 → run x u (q-69)=beatAt u

def Outcome (x : Row) (q : Int) (b : Bool) :=
  if b then High x q else Low x q

private def slot (s : Nat) := match s%13 with
  | 10 => 10
  | 2 | 4 | 9 | 12 => 12
  | _ => 13

private theorem overlap :
    ∀s : Fin 53,0<s.val → slot s.val<14 ∧ 14≤s.val+slot s.val ∧
      beatAt (s.val+slot s.val)≠lost (slot s.val) :=
  by decide +kernel

variable {x : Row} {q : Int} {b : Bool}

theorem High.pulse (h : High x q) : Pulse x q :=
  ⟨(Chorus.report h.strip).mpr h.start,h.clock⟩

theorem Low.clear (h : Low x q) : ¬Heard x q := by
  rintro ⟨s,l,g⟩
  by_cases z : s=0
  · subst s
    exact Bool.false_ne_true (h.start.symm.trans (Chorus.necessary g.1))
  obtain ⟨u,v,d⟩ := overlap ⟨s,by omega⟩ (Nat.pos_of_ne_zero z)
  have a := g.2 _ u
  rw [←run_add,h.clock _ v (by omega)] at a
  exact d a

theorem Low.turn (h : Low x q) :
    (∀u<13,panel (run x (39+u)) q=beat (12+u)) ∧ panel (run x 52) q=beat 12 := by
  have g := Chorus.pulse h.strip
  constructor
  · intro u l
    rw [run_add]
    exact g.1 u l
  rw [show 52=39+13 by decide,run_add,g.2,h.quiet]
  decide

theorem detect (h : Outcome x q b) : Heard x q ↔ b=true := by
  cases b
  · exact iff_of_false (Low.clear h) Bool.false_ne_true
  exact iff_of_true ⟨0,by decide,High.pulse h⟩ rfl

theorem veto {y : Row} (h : High x q) (a : y q≠x q) : ¬Pulse y q :=
  fun z=>a ((Chorus.necessary z.1).trans h.start.symm)

end Rule30.Watched.Control.Seven.Edge.Sound.Port.Tide
