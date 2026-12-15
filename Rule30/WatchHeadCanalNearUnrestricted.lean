import Rule30.WatchHeadCanalNearPack

/-! The closest receiver needs no assumption at infinity.
For each sample, blank out only cells outside the causal cones
of that sample and the opening. -/
namespace Rule30.SparseTag.Tide.Near
open Rotor.Front.Pair.Compass.Queue
open Rotor.Front.Pair.Compass.Queue.Flare
open Column.Heartbeat (lost breaks pulse)
open Cable.Oscillator (count calibrated)
open Two.Feedback.Five.Watch
set_option maxRecDepth 4500
open Tower.Sentry.Canal

variable {T u : Nat} {x : Row}

private theorem bounded (e : u≤T) (h : Key.Open (run x u) (Window.index T) true)
    (i : Nat) :
    ∃ y, run x i 2=run y i 2 ∧
      Window.Rhythm y (run x u (Window.pin T)) (T-u) (u+Window.lag T+1) := by
  let r := max ((3:Int)+↑i) (Window.pin T+↑u+1)
  let y : Row := fun j => if j<r then x j else false
  have g : Window.Blank y := ⟨r,fun j l => if_neg (by omega)⟩
  have w (t : Nat) (j : Int) (l : j<r-↑t) : run y t j=run x t j :=
    (Sluice.ordinary y r t).west (x:=x) (fun _ a => if_pos a) t
      (Nat.le_refl _) j l
  have p := Key.preserved (y:=run y u) h
    (fun j v => w _ _ (by change j<Window.pin T at v;unfold r;omega))
  refine ⟨y,(w _ _ (by unfold r;omega)).symm,?_⟩
  rw [←w u (Window.pin T) (by unfold r;omega)]
  exact Window.beatLate g e p

theorem unrestricted (e : u≤T) (h : Key.Open (run x u) (Window.index T) true) :
    Window.Rhythm x (run x u (Window.pin T)) (T-u) (u+Window.lag T+1) := by
  refine ⟨by unfold Window.lag;omega,?_,?_,?_⟩
  · intro i l
    obtain ⟨_,a,b⟩ := bounded e h i
    exact a.trans (b.prior i l)
  · intro v
    obtain ⟨_,a,b⟩ := bounded e h (u+Window.lag T+1)
    exact ⟨(b.active v).1,a.trans (b.active v).2⟩
  intro v i
  obtain ⟨_,a,b⟩ := bounded e h i
  exact a.trans (b.quiet v i)

theorem freeze (h : Key.Open x (Window.index T) true) (v : x (Window.pin T)=false) :
    ¬Flare.rings x ∧ ∀i,run x i 2=pulse (T+i) := by
  have r := unrestricted (x:=x) (Nat.zero_le T) (by rw [run];exact h)
  rw [run,Nat.sub_zero] at r
  refine ⟨fun p => Bool.false_ne_true (v.symm.trans ((Key.atRest h).mp p)),?_⟩
  intro i
  rw [r.quiet v,Column.Heartbeat.pattern,Nat.mul_zero,Nat.add_zero]

end Rule30.SparseTag.Tide.Near
