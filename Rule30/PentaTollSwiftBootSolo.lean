import Rule30.PentaTollSwiftBootEast

/-! The shortest Swift burst receiver. One ordinary Toll turn
suffices between successive pickups when the same bit is sent on
both header contacts and no other operation is required. -/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo
open Rule30.HiddenTile
open Rule30.Two.Feedback hiding period
open Rule30.HiddenTile.Holly.Home (period)
open Routing.Op (Pins LeftEq)
open Attach (East)
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1200000

/-- Only the low phase is visited. The two unused destination
entries still change the initial physical tape and its radiation. -/
structure Profile where
  dormant : Bool → Five.State

def standard : Profile := ⟨fun _ => 4⟩
def direct : Profile := ⟨fun b => if b then 1 else 3⟩

theorem warm (y : Row) (q : Bool) (u : East) :
    Five.Held (run (Attach.board y q u) 344) y (Eye.state q (u 0)) := by
  let x := Attach.board y q u
  have f : Eye.Edge (Fir.view x (-59)) q := by
    intro k l
    rw [Fir.view,show x=Attach.board y q u from rfl,Attach.board,if_neg (by omega),
      if_pos (by omega),show ((-59:Int)+(0+↑k)+59).toNat=k by omega]
  have a := Ring.settle (y:=y) f (by
    intro i g
    rw [Fir.view,show x=Attach.board y q u from rfl,Attach.board,if_pos (by omega),
      show (-59:Int)+i+59=i by omega])
  have m (z : Row) : Fir.view (Fir.view z (-59)) 59=z := by
    funext j
    rw [Fir.view,Fir.view,←Int.add_assoc]
    simp
  rw [drift,Fir.view_run,m,Fir.view,show (-59:Int)+279=220 by decide,
    show x 220=u 0 by rfl] at a
  exact a

namespace Profile

def destination (p : Profile) (a : Chart.Pair) := if a.1 then p.dormant a.2 else 0
def join (p : Profile) (y : Row) := (Key.burst.slot p.destination).load (gate (Eye.flight y))
def prepare (p : Profile) : Nat → Row
  | 0 => fun _ => false
  | k+1 => p.join (p.prepare k)
def tape (p : Profile) : Row := fun i => if i<0 then p.prepare ((-i).toNat/69537+1) i else false
def rig (p : Profile) := Attach.rig p.tape 69537

theorem same (p : Profile) {x y : Row} {n : Nat} (g : Pins x n y) :
    Pins (p.join x) (69537+n) (p.join y) := by
  rw [show 69537+n=14912+(98+(54527+n)) by omega]
  exact (Key.burst.slot p.destination).guard (gatePins (Eye.guard g))

theorem stable (p : Profile) (u v k : Nat) (a : k≤u) (b : k≤v) :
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

theorem pins (p : Profile) (k : Nat) : Pins p.tape (69537*k) (p.prepare k) := by
  intro j l u
  rw [tape,if_pos u]
  exact p.stable ((-j).toNat/69537+1) k (min ((-j).toNat/69537+1) k) (Nat.min_le_left _ _)
    (Nat.min_le_right _ _) j (by omega) u

theorem steady (p : Profile) : LeftEq p.tape (p.join p.tape) := by
  intro j u
  let k := (-j).toNat/69537
  rw [tape,if_pos u,prepare]
  exact (p.same (p.pins k) j (by unfold k;omega) u).symm

theorem burst (p : Profile) (u : East) :
    let x := Attach.board p.tape false u
    run x 349 (-1)=u 0 ∧ run x 352 (-1)=u 0 ∧
    Eye.Boarding (drift (run x 344) 10270 (-4740)) p.tape false := by
  let x := Attach.board p.tape false u
  have r := warm p.tape false u
  have v : Five.Held (run x 344) (p.join p.tape) (Key.burst.addr (false,u 0)) :=
    ⟨r.base.trans p.steady,r.data⟩
  have a := Key.lamps (k:=.burst) (d:=p.destination) (p:=(false,u 0)) (y:=gate (Eye.flight p.tape)) v
  have b := Key.burst.carries p.destination (false,u 0) (y:=gate (Eye.flight p.tape)) v
  have e := egress (y:=Eye.flight p.tape) b
  rw [more] at e
  rw [←run_add,←run_add] at a
  exact ⟨a.1,a.2,e⟩

theorem closed (p : Profile) : Attach.Closed p.tape 69537 := by
  apply Attach.all
  intro u
  have e := Attach.landed (p.burst u).2.2
  rw [←run_add] at e
  exact e

theorem restored (p : Profile) : Attach.Restored p.tape 69537 := by
  refine ⟨by decide,?_⟩
  intro i l
  have f (u v : East) :
      run (Attach.board p.tape false u) 344 i=run (Attach.board p.tape false v) 344 i :=
    ((warm p.tape false u).base i l).trans ((warm p.tape false v).base i l).symm
  rw [←Attach.encode,Nat.add_comm 344,run_add,p.closed]
  exact f _ _

theorem installed (p : Profile) (b : Bool) (w : List Bool) :
    p.rig.row (b::w)=Attach.board p.tape false (Attach.input b w) := by
  rw [Attach.encode]
  exact p.restored.installed b w

end Profile

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo
