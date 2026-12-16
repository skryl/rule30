import Rule30.CompassQueueFlareDriftMeetBefore

/-! Anywhere on the path to the rail, toggling just the true moving contact locks the site-2 clock permanently, even in the presence of later inputs. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Drift.Meet
open Rule30.Quick.Stop.Free.Port.Cadence
open Mill (trace First double splice slide slideRun slideWord)
open Mill.Socket (bare clock Quiet Hit)
open Bell.Crest.Scan.Relay (Contact)
set_option Elab.async false

variable {x : Row} {p q i n t : Nat}

def changedRow (x : Row) (q i : Nat) :=
  Copy.flip (run x (trial i)) (point q i)
def after (x : Row) (q i : Nat) :=
  splice (trace x 2) (trace (changedRow x q i) 2) (trial i)

theorem near (x : Row) (q i : Nat) :
    slide (changedRow x q i) (offset q i)=Cut.cut (localRow x q i) true := by
  rw [Cut.cut,show Cut.lag true=4 by decide,show Cut.pin true=8 by decide,localRow,
    slideRun,←run_add,show 572*i+7+4=trial i by unfold trial;omega]
  funext j
  rw [changedRow,slide,Copy.flip,Copy.flip,slide,point]
  by_cases e : j=8
  · rw [if_pos (by omega),if_pos e]
  rw [if_neg (by omega),if_neg e]

theorem afterBit (x : Row) (t q i : Nat) :
    after x q i (trial i+t)=run (Cut.cut (localRow x q i) true) t (2-offset q i) := by
  rw [←near,slideRun,slide,Int.sub_add_cancel,after,splice,if_neg (by omega),
    Nat.add_sub_cancel_left,trace]

theorem lock (h : Cut.PulseAt (localRow x q i) 9 true) (t : Nat) :
    after x q i (trial i+t)=clock (trial i+t) := by
  rw [afterBit,clock]
  by_cases g : t=0
  · subst t
    rw [run,Cut.west (Cut.contact h) true _ (by unfold Cut.pin Cut.lag offset;simp;omega)]
    exact same (by unfold Cut.pin Cut.lag trial offset;simp;omega)
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (show 1≤t by omega)
  have c := (Cut.lock h).keep (by decide) u
  have z := c.1 (2-offset q i) (by unfold offset;omega)
  rw [show Cut.delay true=1 by decide,show Cut.phaseAt true=2 by decide,←run_add] at z
  rw [z]
  exact same (by unfold offset trial;omega)

theorem Sent.veto (s : Sent x p) (l : 0<i) (e : p=q+i) :
    Quiet (after x q i) := by
  intro u
  by_cases b : u<trial i
  · rw [after,splice,if_pos b]
    exact s.arrives.1 _ (by unfold endTime trial at *;omega)
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt b)
  exact lock (s.meets l e) t

theorem Sent.transfer (s : Sent x p) (l : 0<i) (g : i≤p) :
    let q := p-i
    pointValue x q i=true ∧
    (∀t<i,pointValue x q t=false) ∧ Quiet (after x q i) ∧
    First (double (trace x 2)) (endTime p) :=
  ⟨s.high l (by omega),fun t b => s.low (by omega),s.veto l (by omega),s.arrives.first⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Drift.Meet
