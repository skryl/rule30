import Rule30.WatchHeadCanalTwinNorDialTail

/-! Complete tapes and two first-empty dates on one schedule. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.TwinNor.Dial
open ForwardLoom.Braid (view)
open Meter.Thirteen
set_option Elab.async false

def time (k : Nat) :=
  if k<5 then beginAt k else if k<11 then 164+(k-5) else 200+Cycle.time k

def display (x : Row) (k : Nat) :=
  if k<5 then boot x k else if k<11 then middle x (k-5) else ending x k

def readAt (y : Nat → Row) (k : Nat) := display (y (time k)) k
def Aligned (y : Nat → Row) (p : Two.Data) :=
  ∀k,Split.Covers p k → readAt y k=(Split.current p k).tape

def localClock (y : Nat → Row) (i : Nat) := y (174+i)

def Terminal (y : Nat → Row) (p : Two.Data) :=
  Aligned y p ∧
  (p.2=false → Link.Quiet (localClock y)) ∧
  (p.2=true → Link.Report (localClock y) (lap p.1) ∧
    Cycle.Miss (localClock y) (time (Split.stop p.1)-174))

variable {x : Row} {d : Int} {p : Two.Data} {k : Nat}

theorem clock (k : Nat) : time k<time (k+1) := by
  by_cases h : k<11
  · have g : ∀i : Fin 11,time i.val<time (i.val+1) := by decide +kernel
    exact g ⟨k,h⟩
  rw [time,if_neg (by omega),if_neg h,time,if_neg (by omega),if_neg (by omega)]
  exact Nat.add_lt_add_left (Cycle.increasing k) _

theorem Start.aligned (h : Start x d p) : Aligned (run (view x d)) p := by
  intro i l
  rw [readAt,time,display]
  by_cases e : i<5
  · rw [if_pos e,if_pos e]
    exact h.boots e
  rw [if_neg e,if_neg e]
  by_cases g : i<11
  · rw [if_pos g,if_pos g,run_add]
    have r := h.panel.read (i:=i-5) (by omega)
    rw [show 5+(i-5)=i by omega] at r
    exact r
  rw [if_neg g,if_neg g,show 200+Cycle.time i=164+(10+(26+Cycle.time i)) by omega,run_add]
  exact h.panel.tail (by omega) l

theorem Start.terminal (h : Start x d p) : Terminal (run (view x d)) p := by
  have g : localClock (run (view x d))=later (run (view x d) 164) := by
    funext i
    rw [localClock,later,←run_add,show 174+i=164+(10+i) by omega]
  refine ⟨h.aligned,?_,?_⟩
  · rcases p with ⟨a,b⟩
    intro l
    change b=false at l
    subst b
    rw [g];exact h.panel.off
  rcases p with ⟨a,b⟩
  intro l
  change b=true at l
  subst b
  rw [g]
  have u := h.panel.on
  refine ⟨u,?_⟩
  rw [show time (Split.stop (a,true).1)-174=Cycle.date (lap a)+13 by cases a <;> rfl]
  exact u.2.2.2.2

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.TwinNor.Dial
