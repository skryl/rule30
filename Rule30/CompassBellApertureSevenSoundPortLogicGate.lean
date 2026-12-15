import Rule30.CompassBellApertureSevenSoundPortLogicClock

/-! Stationary observations of the same eight Rule 30 orbits. -/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Port.Logic
open Rotor.Front.Pair.Compass.Queue
open Tower.Sentry

def returns (p a b : Bool) : Nat :=
  if p then 16 else if !a then 20 else if b then 62 else 52

def signal (p a b : Bool) := test (returns p a b)
def date (p a b : Bool) := signal p a b+8

set_option maxRecDepth 14000
set_option maxHeartbeats 8000000
set_option Elab.async false

private theorem check :
    ∀p a b,accepts p a b=true →
      Canal.inspect (Duo.checkLast p) (signal p a b) 0 (payload p a b)=true := by
  decide +kernel

private theorem safe :
    ∀p a b,accepts p a b=false →
      Canal.inspect Canal.sleeps 559 0 (payload p a b)=true := by
  decide +kernel

variable (p a b : Bool)

theorem deliver (e : accepts p a b=true) :
    let x := physical p a b
    let n := returns p a b
    Armed x ∧ Clear x n ∧ sample x n=false ∧ Duo.Last (run x (test n)) p ∧
    Break x (date p a b) := by
  intro x n
  obtain ⟨q,z,o,f⟩ := Canal.inspected (check p a b e) 0
  have u : Duo.Last (run x (test n)) p := by
    change Duo.Last (run (Canal.lay 0 0 (payload p a b)) (signal p a b)) p
    rw [f]
    exact Duo.last o
  have g : Quiet x (test n) := fun i l d => (q.1 i l).2 ((Canal.atZero _).mp d)
  have h : Armed x := ⟨Canal.lower 0 0 (payload p a b),fun i l=>g _ (by unfold test;omega)⟩
  have v : Clear x n := by
    intro i l
    exact survive h (n:=i) (fun j s=>g _ (by unfold test at *;omega)) i (by omega)
  exact ⟨h,v,Duo.vetoed u,u,(departure h v (Duo.vetoed u)).2⟩

theorem ongoing (e : accepts p a b=false) :
    let x := physical p a b
    Armed x ∧ Rings x ∧ ∀i,sample x i=true ∧ Fired (Tower.Sentry.flip (run x (test i)) 4) := by
  intro x
  have g : ¬Watched.alarm.eventually x := Canal.absent (n:=0) (Canal.silent (safe p a b e) 0)
  have h : Armed x := ⟨Canal.lower 0 0 (payload p a b),fun _ _ z=>g ⟨_,z⟩⟩
  have q := Sound.quiet h.1 g
  exact ⟨h,q,fun n=>⟨(characterize h).2.2.mp q n,(always h q n).2⟩⟩

theorem result :
    let c := clock p a b
    let x := code.row [p,a,b]
    x=c.x ∧ Armed x ∧
    (alarmBit.eventually x ↔ empty p a b) ∧
    (Failed x ↔ empty p a b) ∧
    (Rings x ↔ ¬empty p a b) := by
  dsimp only
  rw [encoded,decision]
  cases e : accepts p a b with
  | true =>
    have g := deliver p a b e
    have h := g.2.2.2.2
    exact ⟨rfl,g.1,iff_of_true ⟨_,h.first.1⟩ rfl,iff_of_true h.failed rfl,
      iff_of_false (fun u=>u.safe.2 h.failed) (by simp)⟩
  | false =>
    have g := ongoing p a b e
    have h := g.2.1
    exact ⟨rfl,g.1,iff_of_false h.safe.1 (by decide),iff_of_false h.safe.2 (by decide),
      iff_of_true h (by decide)⟩

end Rule30.Watched.Control.Seven.Edge.Sound.Port.Logic
