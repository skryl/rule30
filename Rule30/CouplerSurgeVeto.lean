import Rule30.CouplerSurgeTrain

/-! The actual first clearance is a single-site veto for the
entire future pulse family of this command. The diagnostic is
separate from the untouched positive and quiet executions. -/
namespace Rule30.Coupler.Surge
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Track (machine)
open Rotor.Front.Pair.Compass
open Queue (Panel panel launch)
open Queue.Flare.Focus.Path (elapsed reaches)
open Weave.QueueRun (seed)
open Return (prog atStep)
open Beacon (Fires tap)
open HeadContact (Clear)
set_option maxHeartbeats 320000
set_option maxRecDepth 6200
set_option Elab.async false

variable {P u : Word} {j : Nat} {b : Bool}

def cut (P u : Word) (j n : Nat) :=
  run (Beacon.edit P u j) (tick P u j n-Beacon.time P u j 0)

theorem later (P u : Word) (j n : Nat) : Beacon.time P u j 0<tick P u j n := by
  have e : 0<(plate P).P := (plate P).e.positive _
  apply Nat.mul_lt_mul_of_pos_left _ e
  rw [Beacon.stamp,mark,Queue.skip,if_neg (by decide)]
  have := Nat.two_pow_pos (3*j+1)
  omega

theorem changed (P u : Word) (j n : Nat) :
    Rightmost (cut P u j n) (rail P u j n) (tap P j+↑(tick P u j n)) := by
  have g : Rightmost (Beacon.edit P u j)
      (run (base P u) (Beacon.time P u j 0)) (tap P j+↑(Beacon.time P u j 0)) := by
    constructor
    · simp [Beacon.edit,Queue.Flare.Copy.flip,Beacon.port,base]
    intro i l
    rw [Beacon.edit,Queue.Flare.Copy.flip,Beacon.port,if_neg (by omega)];rfl
  have y := later P u j n
  have t := g.after (tick P u j n-Beacon.time P u j 0)
  rw [←run_add,Nat.add_sub_of_le (Nat.le_of_lt y),show
    tap P j+↑(Beacon.time P u j 0)+↑(tick P u j n-Beacon.time P u j 0:Nat)=
      tap P j+↑(tick P u j n) by omega] at t
  exact t

theorem quietAfter (f : Fires P u j false) (n : Nat) :
    ¬Hit (cut P u j n) (station P u j n) (lag P j) := by
  let x : Row := fun i => cut P u j n (i+↑(tick P u j n))
  let q := plate P
  let k := rank j
  have v : Rightmost x (board P u j n) (q.tap k) :=
    ⟨(changed P u j n).1,fun i h => (changed P u j n).2 _ (Int.add_lt_add_right h _)⟩
  have p := (q.blank (k+2) _).mp (release f n)
  have d : q.tap (k+2)<q.tap k := q.decreasing (by omega)
  have o := q.geometry k
  have h : board P u j n (q.tap k)=false := p.2 _ d (by omega)
  have c : q.clear k (board P u j n)=true :=
    (q.blank ..).mpr ⟨p.1,fun i l a => p.2 i (by omega) a⟩
  have y : q.clear k x=true := by
    rw [Queue.Panel.clear,Queue.Panel.band]
    intro i l a
    rw [v.2 i l]
    exact (q.band _ _ _).mp c i l a
  have z : x (q.tap k)=true := by
    rw [Bool.eq_not_of_ne v.1,h];rfl
  have w := stopped q y z
  have a (i : Nat) (s : Int) :
      run x i s=run (cut P u j n) i (s+↑(tick P u j n)) := by
    induction i generalizing s with
    | zero => rfl
    | succ i ih =>
      rw [run,run,Rule30.step,Rule30.step,ih,ih,ih,
        show s-1+↑(tick P u j n)=s+↑(tick P u j n)-1 by omega,
        show s+1+↑(tick P u j n)=s+↑(tick P u j n)+1 by omega]
  simp only [Hit,a] at w
  rw [show station P u j n=Copper.site q k+↑(tick P u j n) by
    unfold station start lag Copper.site q k;omega]
  exact w

end Rule30.Coupler.Surge
