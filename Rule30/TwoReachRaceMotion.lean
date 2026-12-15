import Rule30.TwoReachRaceToggle

/-!
Perpetual motion selected by the borrow of a physical two-counter
decision. One finite patch, common periodic stock and a blank right
tail suffice for every positive observation time.
-/
namespace Rule30.Two.Reach.Race.Motion
open Feedback.Five
open Rotor.Front.Pair (Program)
open Rotor.Front.Pair.Compass (stock bit Active Record)

def program (r : Router) (a : Rearm.Command) := [r.tile,a.tile]
def growing (r : Router) (a : Rearm.Command) := Velocity.growing (program r a)
def magnitude (r : Router) (a : Rearm.Command) (q : Bool) := r.issue q && decide (a.a=0)

def size (w t : Nat) := w+101*((35*t+113)/101)-11*t
def period : Period := ⟨List.ofFn (fun i : Fin 101 => stock 0 (-1-i.val)),
  by rw [List.length_ofFn];decide⟩

def patch (ds : List Guarded.Tile) (q : Bool) :=
  let n := size (Velocity.width ds 0) (Velocity.time ds 0)
  Feedback.patch period (fun _ => -↑n) (fun _ => n+2) (fun _ => Velocity.growing ds q)

theorem bounds (w t : Nat) :
    w+24*t+13≤size w t ∧ size w t≤w+24*t+113 ∧ (size w t+11*t-w)%101=0 := by
  unfold size
  omega

theorem built (ds : List Guarded.Tile) (q : Bool) :
    (patch ds q).row []=Velocity.growing ds q := by
  let w := Velocity.width ds 0
  let t := Velocity.time ds 0
  have c := bounds w t
  apply Feedback.patched
  · intro i hi
    change i< -(size w t:Int) at hi
    change period.read (-↑(size w t)-i-1).toNat=Velocity.growing ds q i
    rw [Velocity.growing.fixed ds q i (by change i< -13-(w:Int)-24*t;omega)]
    simp only [period,Period.read,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn,stock]
    apply bit.same
    unfold w t at *
    omega
  intro i hi
  change -(size w t:Int)+↑(size w t+2:Nat)≤i at hi
  exact Velocity.blank ds Velocity.arm q i (by omega)

variable (r : Router) (a : Rearm.Command)

theorem act (q : Bool) :
    Guarded.compute (program r a) q=magnitude r a q := by
  change a.apply (!r.issue q)=_
  rw [Rearm.Command.apply,Bool.not_not]
  rfl

theorem unbounded (q : Bool) (m : Nat) (l : 0<m) :
    let ds := program r a
    let x := (patch ds q).row []
    r.Seen x ∧ Rearm.Step (Rearm.align (r.tile.exit x) a) a ∧
      Record (Velocity.magnitude (magnitude r a q) m) (Velocity.station x ds m) ∧
      run x (Velocity.time ds m) (3+Velocity.time ds m-Velocity.width ds m)=(!magnitude r a q) := by
  obtain ⟨h,u⟩ := Velocity.unbounded (program r a) q m l
  rw [act] at u
  dsimp only
  rw [built]
  exact ⟨h.1,h.2.2.2.1,u⟩

theorem journey (p : Program) (q : Bool) (m : Nat) :
    let ds := program r a
    let x := Velocity.machine ds p q
    r.Seen x ∧ Rearm.Step (Rearm.align (r.tile.exit x) a) a ∧
      Active p m (Rotor.Front.Pair.Compass.count p (magnitude r a q).toNat m)
        (Velocity.station x ds (m+1)) := by
  obtain ⟨h,u⟩ := Velocity.journey (program r a) p q m
  rw [act] at u
  exact ⟨h.1,h.2.2.2.1,u⟩

def choose (x : Job d) (y : Job e) (h : Nat) := Decision.compile x y h (fun _ t => t)
def zero := Rearm.loop 0 0

theorem trigger {d e : Shape} (x : Job d) (y : Job e) (h : Nat) (q : Bool) (m : Nat) (l : 0<m) :
    let ds := program (choose x y h) zero
    let v := (patch ds q).row []
    run v (Velocity.time ds m) (3+Velocity.time ds m-Velocity.width ds m)=false ↔
      Coincide x y h := by
  have g := (unbounded (choose x y h) zero q m l).2.2.2
  dsimp only
  rw [g,magnitude,choose,Decision.issue,← tie_iff]
  simp [zero,Rearm.loop]

theorem first_five {d e : Shape} (x : Job d) (y : Job e) (u : d.m+1≤5)
    (q : Bool) (m : Nat) (l : 0<m) :
    let ds := program (choose x y d.limit) zero
    let v := (patch ds q).row []
    run v (Velocity.time ds m) (3+Velocity.time ds m-Velocity.width ds m)=false ↔
      EqualTime x y := by
  rw [← end_tie x y (Shape.complete_to_five u),tie_iff]
  exact trigger _ _ _ _ _ l

end Rule30.Two.Reach.Race.Motion
