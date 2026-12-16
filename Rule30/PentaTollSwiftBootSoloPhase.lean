import Rule30.PentaTollSwiftBootSoloOrbit

/-! Keep a live one-bit phase across single open turns. It may
update by any fixed binary function of the preceding phase and
input. The periodic western installation still works for all tails. -/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo
open Rule30.HiddenTile
open Rule30.Two.Feedback hiding period
open Rule30.HiddenTile.Holly.Home (period)
open Routing.Op (Pins LeftEq)
open Attach (East)
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1500000

structure Phase where
  update : Bool → Bool → Bool

namespace Phase

def destination (p : Phase) (a : Chart.Pair) := Eye.launchState (p.update a.1 a.2)
def join (p : Phase) (y : Row) := (Key.burst.slot p.destination).load (gate (Eye.flight y))
def prepare (p : Phase) : Nat → Row
  | 0 => fun _ => false
  | k+1 => p.join (p.prepare k)
def tape (p : Phase) : Row := fun i => if i<0 then p.prepare ((-i).toNat/69537+1) i else false
def rig (p : Phase) := Attach.rig p.tape 69537

theorem same (p : Phase) {x y : Row} {n : Nat} (g : Pins x n y) :
    Pins (p.join x) (69537+n) (p.join y) := by
  rw [show 69537+n=14912+(98+(54527+n)) by omega]
  exact (Key.burst.slot p.destination).guard (gatePins (Eye.guard g))

theorem stable (p : Phase) (u v k : Nat) (a : k≤u) (b : k≤v) :
    Pins (p.prepare u) (69537*k) (p.prepare v) := by
  induction k generalizing u v with
  | zero => intro i g h;simp at g;omega
  | succ k ih =>
    cases u with
    | zero => omega
    | succ u =>
      cases v with
      | zero => omega
      | succ v =>
        rw [prepare,prepare,show 69537*(k+1)=69537+69537*k by omega]
        exact p.same (ih u v (by omega) (by omega))

theorem pins (p : Phase) (k : Nat) : Pins p.tape (69537*k) (p.prepare k) := by
  intro j l u
  rw [tape,if_pos u]
  exact p.stable ((-j).toNat/69537+1) k (min ((-j).toNat/69537+1) k) (Nat.min_le_left _ _)
    (Nat.min_le_right _ _) j (by omega) u

theorem steady (p : Phase) : LeftEq p.tape (p.join p.tape) := by
  intro j u
  let k := (-j).toNat/69537
  rw [tape,if_pos u,prepare]
  exact (p.same (p.pins k) j (by unfold k;omega) u).symm

variable (p : Phase)

theorem transition (q : Bool) (u : East) :
    let x := Attach.board p.tape q u
    Eye.Boarding (drift (run x 344) 10270 (-4740)) p.tape (p.update q (u 0)) := by
  let x := Attach.board p.tape q u
  have r := warm p.tape q u
  have v : Five.Held (run x 344) (p.join p.tape) (Key.burst.addr (q,u 0)) :=
    ⟨r.base.trans p.steady,r.data⟩
  have b := Key.burst.carries p.destination (q,u 0) (y:=gate (Eye.flight p.tape)) v
  have e := egress (y:=Eye.flight p.tape) b
  rw [more] at e
  exact e

theorem step (q : Bool) (u : East) :
    let x := Attach.board p.tape q u
    run x 69537=Attach.board p.tape (p.update q (u 0)) (Attach.east (run x 69537)) := by
  have h := Attach.landed (p.transition q u)
  rw [←run_add] at h
  exact h

theorem restored : Attach.Restored p.tape 69537 := by
  refine ⟨by decide,?_⟩
  intro i l
  have f (q : Bool) (u v : East) :
      run (Attach.board p.tape q u) 344 i=run (Attach.board p.tape false v) 344 i :=
    ((warm p.tape q u).base i l).trans ((warm p.tape false v).base i l).symm
  rw [←Attach.encode,Nat.add_comm 344,run_add]
  have h := p.step false (Attach.input false [])
  dsimp only at h
  rw [h]
  exact f _ _ _

def raw (b : Bool) (w : List Bool) := p.rig.row (b::w)
def phase (x : Row) : Nat → Bool
  | 0 => false
  | j+1 => p.update (phase x j) (seen x j)

theorem installed (b : Bool) (w : List Bool) :
    p.raw b w=Attach.board p.tape false (Attach.input b w) := by
  rw [raw,Attach.encode]
  exact p.restored.installed b w

theorem orbit (b : Bool) (w : List Bool) (j : Nat) :
    let x := p.raw b w
    run x (69537*j)=Attach.board p.tape (p.phase x j) (Attach.east (run x (69537*j))) := by
  dsimp only
  induction j with
  | zero => rw [Nat.mul_zero,run,phase,p.installed,Attach.extract]
  | succ j ih =>
    rw [Nat.mul_succ,run_add,phase]
    have g := p.step (p.phase (p.raw b w) j) (Attach.east (run (p.raw b w) (69537*j)))
    dsimp only at g
    rw [←ih] at g
    exact g

theorem packet (b : Bool) (w : List Bool) (j : Nat) :
    let x := p.raw b w
    Five.Held (run x (69537*j+344)) (p.join p.tape) (Key.burst.addr (p.phase x j,seen x j)) := by
  have h := warm p.tape (p.phase (p.raw b w) j) (Attach.east (run (p.raw b w) (69537*j)))
  have t := p.orbit b w j
  dsimp only at t
  rw [←t,←run_add] at h
  exact ⟨h.base.trans p.steady,h.data⟩

end Phase
end Rule30.Penta.Toll.Swift.Hold.Boot.Solo
