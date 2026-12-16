import Rule30.FlareBeamSignal
import Rule30.CompassQueueFlareBack
import Rule30.DoubleRelayBobbinTrackQuietDock

/-! Install a plain Flare edge at an appointed beam. The preparation uses only the strict past on two moving rays. From the start it preserves the entire source at and above the incoming ray. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Beam
open Center (word_bit)
open Center.Reverse (short crop)
open Center.Reverse renaming word → wrd
open DoubleRelay.Bobbin.Track
set_option Elab.async false
variable {x y : Row} {t u n m i j k r : Nat} {a : Int} {b : Bool}

open Quick.Seven.Library.Steer.Back (repair restore)

def target (x : Row) (t : Nat) (a : Int) : Row :=
  fun i => if i<a then bit (124+(i-a)) else run x t i

def fitted (x : Row) (t : Nat) (a : Int) :=
  repair x t (a-1) (target x t a)

theorem restoreAt (x : Row) (t : Nat) (a : Int) :
    run (fitted x t a) t=target x t a ∧
    ∀u≤t,∀i>a-1-↑t+↑u,run (fitted x t a) u i=run x u i := by
  apply restore
  intro i l
  rw [target,if_neg (by omega)]

theorem upper (x : Row) (t : Nat) (a : Int) (u : Nat) (i : Int) (l : a-↑t+↑u≤i) :
    run (fitted x t a) u i=run x u i := by
  induction u generalizing i with
  | zero => exact (restoreAt ..).2 _ (by omega) _ (by omega)
  | succ u ih =>
    rw [run,run,Rule30.step,Rule30.step,ih _ (by omega),ih _ (by omega),ih _ (by omega)]

def past (x : Row) (t : Nat) (a : Int) (i : Fin t) :=
  let q := a-↑t+↑i.val
  (run x i.val q,run x i.val (q+1))

def plate (t : Nat) (a : Int) (f : Fin t → Bool × Bool) :=
  Quiet.Dock.west t f (a-1) (fun i => bit (124+(i-a)))

def install (x : Row) (t : Nat) (a : Int) : Row :=
  fun i => if i<a-↑t then plate t a (past x t a) i else x i

theorem reconstruction (x : Row) (t : Nat) (a : Int) :
    install x t a=fitted x t a := by
  funext i
  rw [install]
  split
  next l =>
    apply Quiet.Dock.solve
    · intro p u
      rw [(restoreAt ..).1,target,if_pos (by omega)]
    · intro s
      simp only [past,Int.sub_add_cancel]
      rw [upper _ _ _ _ _ (by omega),upper _ _ _ _ _ (by omega)]
    omega
  next l => exact (upper x t a 0 _ (by omega)).symm

theorem rays (x : Row) (t : Nat) (a : Int) (u : Nat) (i : Int) (l : a-↑t+↑u≤i) :
    run (install x t a) u i=run x u i := by
  rw [reconstruction,upper _ _ _ _ _ l]

theorem holds (x : Row) (t : Nat) (a : Int) : Cover (install x t a) t a := by
  intro i l
  rw [reconstruction,(restoreAt ..).1,target,if_pos l]

theorem beam (h : Quiet.Beam x t a b r) : Quiet.Beam (install x t a) t a b r := by
  refine ⟨?_,fun i l k => ?_⟩
  · rw [rays _ _ _ _ _ (by omega),h.1]
  rw [rays _ _ _ _ _ (by omega),h.2 _ l k]

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Beam
