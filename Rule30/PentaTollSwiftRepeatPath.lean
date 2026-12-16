import Rule30.PentaTollSwiftRepeatGuard
import Rule30.PentaTollSwiftRepeatBeat
import Rule30.PentaTollEyeAlarm

/-! A clocked one-cell detector. On the reporting phase the height
of the western clock bit is the complement of the spatial report.
At all other times the fixed, common west supplies a high. The
address table is independent of the program and of all observations. -/
namespace Rule30.Penta.Toll.Swift.Guard
open Rule30.HiddenTile
open Rule30.HiddenTile.Holly.Home (period)
set_option Elab.async false
set_option maxHeartbeats 3000000

variable {x z : Row} {H : Nat} {v : Nat → Rule30.Two.Feedback.Five.State}

theorem trace (h : Eye.Watch x v) : Port.Trace (run x) v :=
  ⟨fun k {_} a b => h.blank k a b,h.hears⟩

theorem start (h : Eye.Watch x v) (a : 20000≤H) : Starts x H := by
  have b : run x 11266 (-5590)=true := (((trace h).clock (Port.base 0)).mpr ⟨0,rfl⟩).2 0
  apply Classical.byContradiction
  intro g
  have e := clear x 11266 (-5590) (by
    intro i l u
    exact Bool.eq_false_iff.mpr fun r => g ⟨i,by omega,by omega,r⟩)
  rw [b] at e
  exact Bool.noConfusion e

def path (z : Row) (H t : Nat) : Int :=
  if t%69537=11561 then -5590 else site z H t

theorem cycle (z : Row) (a : H%69537=0) (t : Nat) :
    path z H (t+H)=path z H t := by
  simp only [path,site,Nat.add_mod t H 69537,a,Nat.add_zero,Nat.mod_mod,Nat.add_mod_right]

theorem bound (h : Eye.Watch x v) (g : Restores x z H) (a : 20000≤H) (t : Nat) :
    -4*(H:Int)≤path z H t ∧ path z H t<0 := by
  obtain ⟨l,u,_⟩ := signal g (start h a) t
  unfold path
  split <;> omega

/-- The raw bit test runs at every tick, including startup.
Its times are exactly those of the plate translated by 326. -/
theorem reports (h : Eye.Watch x v) (g : Restores x z H) (a : 20000≤H) (t : Nat) :
    run x t (path z H t)=false ↔ ∃u,t=u+326 ∧ plate.fires (run x u) := by
  constructor
  · intro e
    rw [path] at e
    split at e
    · rename_i r
      let k := t/69537
      have eq : t=Port.base k+396 := by unfold k Port.base period;omega
      rw [eq,(trace h).level] at e
      refine ⟨anchor k,by unfold Port.base anchor at *;omega,(h.spatial _).mpr ⟨k,rfl,?_⟩⟩
      simpa using e
    rw [(signal g (start h a) t).2.2] at e
    exact Bool.noConfusion e
  · rintro ⟨u,rfl,d⟩
    obtain ⟨k,rfl,b⟩ := (h.spatial u).mp d
    rw [path,if_pos (by unfold anchor period;omega),
      show anchor k+326=Port.base k+396 by unfold Port.base anchor;omega,
      (trace h).level,b]
    decide

end Rule30.Penta.Toll.Swift.Guard
