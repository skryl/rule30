import Rule30.ForkSelector
import Rule30.RawLaunch

/-!
Repeat the data-dependent turn at the same reference site. At the
start of each round an optional finite list of gate commands computes
the selector. Then the physical path reflects that computed bit.
-/
namespace Rule30.Fork
open Motion ReturnMemory Reflect
open FastReturn (rail)
open FiniteDriver (Machine)

def reset (r : Nat) (y : Tape) : Tape :=
  Gate.hold.load (route (rail y r) (28+6*r) 0)

def control (u : List Cmd) (r : Nat) (y : Tape) :=
  program (tape (reset r y)) u

def ticks (u : List Cmd) (r : Nat) := Reflect.duration u+(333+70*r)

def next (u : List Cmd) (b : Bool) := !answer u b

variable {x : Row} {j : Int} {b : Bool} {y : Tape} {u : List Cmd} {r : Nat}

theorem leave (p : Live x j b (tape (reset r y))) :
    Travel (run x 33) (j-20) b (rail y r) (28+6*r) 0 := by
  have e := resume p
  have a := Reflect.turn (g:=.hold) e.data e.left
  rw [←run_add,show j-13-7=j-20 by omega,Gate.send,Bool.not_not] at a
  exact ⟨a.1,a.2⟩

theorem checkpoint (p : Live x j b (tape (reset r y))) :
    Live (run x (333+60*r)) (j+6*(r:Int)) (!b) (rail y r) := by
  have e := (leave p).returning
  rw [←run_add,show j-20+↑(28+6*r:Nat)-8=j+6*(r:Int) by omega,
    show 33+(10*(28+6*r)+20)=333+60*r by omega] at e
  exact ⟨e.1,e.2⟩

theorem return_bit (p : Live x j b (tape (reset r y))) :
    Live (run x (333+70*r)) j (!b) y := by
  have e := checkpoint p
  have a := FastReturn.advance e.data e.left
  rw [←run_add,Int.add_sub_cancel,show 333+60*r+10*r=333+70*r by omega] at a
  exact ⟨a.1,a.2⟩

theorem enter (p : Live x j b (control u r y)) :
    Live (run x (Reflect.duration u)) j (answer u b) (tape (reset r y)) :=
  p.execute

theorem step_round (p : Live x j b (control u r y)) :
    Live (run x (ticks u r)) j (next u b) y := by
  rw [ticks,run_add]
  exact return_bit (enter p)

def device (u : List Cmd) (r : Nat) : Machine :=
  (MotionDriver.build u).comp ((compile script).comp ((MotionDriver.approach 1).comp
    ((MotionDriver.gate .hold).comp ((MotionDriver.leave (28+6*r)).comp
      (MotionDriver.reflect.comp (MotionDriver.approach r))))))

theorem device_ok (u : List Cmd) (r : Nat) (y : Tape) :
    (device u r).run y=control u r y := by
  rw [device,Machine.combine,MotionDriver.build_ok,Machine.combine,compile_ok,
    Machine.combine,MotionDriver.approach_ok,Machine.combine,MotionDriver.gate_ok,
    Machine.combine,MotionDriver.leave_ok,Machine.combine,MotionDriver.approach_ok,
    MotionDriver.reflect_ok]
  rfl

theorem delayed (u : List Cmd) (r : Nat) : (device u r).delayed := by
  cases u with
  | nil => intro a b; rfl
  | cons c u => exact (MotionDriver.delayed c u).comp _

def wire (u : List Cmd) (r : Nat) := (device u r).source

theorem fixed (u : List Cmd) (r : Nat) : control u r (wire u r)=wire u r := by
  rw [←device_ok]
  exact (device u r).fixed (delayed u r)

def state (u : List Cmd) (b : Bool) : Nat → Bool
  | 0 => b
  | n+1 => next u (state u b n)

theorem loop (p : Live x j b (wire u r)) (n : Nat) :
    Live (run x (n*ticks u r)) j (state u b n) (wire u r) := by
  induction n with
  | zero => simpa [run,state]
  | succ n ih =>
    rw [Nat.succ_mul,run_add,state]
    rw [←fixed u r] at ih
    exact step_round ih

def seed (u : List Cmd) (r : Nat) (v : Fin 16) := RawLaunch.row 0 (wire u r) v

def time (u : List Cmd) (r n : Nat) := 30+n*ticks u r+Reflect.duration u

def result (u : List Cmd) (v : Fin 16) (n : Nat) := answer u (state u (RawLaunch.value v) n)

theorem input (u : List Cmd) (r : Nat) (v : Fin 16) (i : Nat) (hi : i<4) :
    seed u r v (15+↑i)=v.val.testBit i :=
  (RawLaunch.prepared 0 (wire u r) v).bit i hi

theorem other (u : List Cmd) (r : Nat) (v w : Fin 16) (i : Int)
    (hi : i<15 ∨ 18<i) : seed u r v i=seed u r w i :=
  RawLaunch.independent 0 _ _ _ _ hi

theorem decision (u : List Cmd) (r : Nat) (v : Fin 16) (n : Nat) :
    Live (run (seed u r v) (time u r n)) 0 (result u v n)
      (tape (reset r (wire u r))) := by
  have e := loop (RawLaunch.prepared 0 (wire u r) v).loaded n
  rw [←run_add] at e
  change Live (run (seed u r v) _) _ _ _ at e
  rw [←fixed u r] at e
  rw [time,run_add]
  exact enter e

theorem routes (u : List Cmd) (r : Nat) (v : Fin 16) (n : Nat) :
    let t := time u r n
    let z := run (seed u r v) (t+14)
    run (seed u r v) t 1=result u v n ∧
    (In z (-7) true ↔ result u v n=false) ∧
    (Out z 1 false ↔ result u v n=true) ∧
    (result u v n=true → Out (run z 10) 2 false) ∧
    Live (run z 10) (-13) (!(result u v n)) (reset r (wire u r)) := by
  dsimp only
  have p := decision u r v n
  have m := select p
  rw [run_add _ _ 14]
  refine ⟨p.read,m.path.1,m.out_iff,?_,m.resume⟩
  intro e
  rw [e] at m
  exact m.positive.2.2

theorem updated (u : List Cmd) (r : Nat) (v : Fin 16) (n : Nat) :
    let t := time u r n
    run (seed u r v) (t+24) (-12)=(!(result u v n)) ∧
    (∀ i : Nat, i<28+6*r →
      run (seed u r v) (t+(33+(10*i+2))) (-19+↑i)=result u v n) ∧
    run (seed u r v) (t+(333+70*r)) 1=(!(result u v n)) := by
  dsimp only
  have p := decision u r v n
  rw [run_add _ _ 24,run_add _ _ (333+70*r)]
  refine ⟨(resume p).read,?_,(return_bit p).read⟩
  intro i hi
  rw [run_add,run_add]
  simpa only [show (0:Int)-20+i+1= -19+↑i by omega] using (leave p).sample i hi

theorem physical (r : Nat) (v : Fin 16) :
    let x := seed [] r v
    Out (run x 44) 1 false ↔ (!(x 15 && x 16 && x 17 && x 18))=true := by
  have a := RawLaunch.computes (RawLaunch.prepared 0 (wire [] r) v)
  have h := routes [] r v 0
  change run (seed [] r v) 30 1=(!(seed [] r v 15 && seed [] r v 16 &&
      seed [] r v 17 && seed [] r v 18)) at a
  have eq : time [] r 0=30 := by simp [time,Reflect.duration]
  dsimp only at h ⊢
  rw [eq] at h
  rw [←a,h.1]
  exact h.2.2.1

end Rule30.Fork
