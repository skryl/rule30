import Rule30.WatchHeadCanalSoloArmedClock

/-! The stationary detector listens on every raw tick.
The moving predicate is used to prove exactly when the detector fires. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.Armed
open Quick.Seven.Library
open Steer (Present)
open Packet (Has)
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000

def Following (x : Row) (j : Int) := Live x j ∨ Present x j true

def Request (x : Row) (j : Int) := ∃m : Nat,
  Live (run x (11*m)) (j+↑m) ∧ Launch (run x (11*(m+1))) (j+↑(m+1:Nat))

variable {x : Row} {j : Int}

theorem Live.west (h : Live x j) : ∀i<j,x i=Steer.wall j i :=
  h.elim (fun a => a.west) (fun b => b.west)

theorem Following.west (h : Following x j) : ∀i<j,x i=Steer.wall j i :=
  h.elim (fun a => a.west) (fun b => b.below)

theorem Following.advance (h : Following x j)
    (g : Live x j → ¬Launch (run x 11) (j+1)) : Following (run x 11) (j+1) := by
  rcases h with a|b
  · rcases a.options with u|v|z
    · exact .inl u
    · exact .inr v
    exact False.elim (g a z)
  exact .inr b.next

theorem Following.continuous (h : Following x j) (q : ¬Request x j) (m : Nat) :
    Following (run x (11*m)) (j+↑m) := by
  induction m with
  | zero => simpa [run]
  | succ m ih =>
    rw [Nat.mul_succ,run_add,Int.natCast_succ,←Int.add_assoc]
    apply ih.advance
    intro a l
    apply q
    refine ⟨m,a,?_⟩
    rw [Nat.mul_succ,run_add,Int.natCast_succ,←Int.add_assoc]
    exact l

theorem Following.silent (h : Following x j) (l : 11≤j) (q : ¬Request x j) :
    Quiet x j := by
  intro t
  let m := t/11
  let r := t%11
  have a : t=11*m+r := by unfold m r;omega
  have u : r<11 := by unfold r;omega
  have w := (h.continuous q m).west
  have e : run (run x (11*m)) r 0=run (Steer.wall (j+↑m)) r 0 :=
    light_cone (fun i _ _ => w _ (by omega))
  rw [a,run_add,e,Steer.run_wall]
  unfold beatAt Steer.wall Steer.base
  congr 2;omega

theorem Request.disrupt (h : Request x j) (l : 13≤j) : ¬Quiet x j := by
  intro q
  obtain ⟨m,_,g⟩ := h
  exact g.disrupt (by omega) (q.later (by omega))

theorem Following.station (h : Following x j) (l : 137≤j) :
    Alarm x ↔ Request x j := by
  constructor
  · intro e
    exact Classical.byContradiction (fun q => quiet (h.silent (by omega) q) e)
  intro q
  exact Classical.byContradiction (fun f => q.disrupt (by omega) (unbroken h.west l f))

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.Armed
