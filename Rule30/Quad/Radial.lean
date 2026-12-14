import Rule30.Quad.Flight

/-!
An unbounded chain of NOR gates. Each takes its first input from
the preceding gate. Its second input is the current raw neighbor.
The controller is restored for every possible combination.
-/
namespace Rule30.Quad.Radial
open Flight
open Motion (Left Tape)
open ReturnMemory (Out departing)
open FiniteDriver (Machine)
open Compact (Suffix)

def device (d : Nat) :=
  (MotionDriver.emit [(true,false)]).comp
    ((Adapter.driver Flight.block 28 14).comp
      ((MotionDriver.leave (14+d)).comp (MotionDriver.emit Flight.receive)))

def wire (d : Nat) := (device d).source
def land (d : Nat) := Motion.code (wire d) Flight.receive
def path (d : Nat) := departing (land d) (14+d)
def load (d : Nat) := send (path d)

theorem fixed (d : Nat) : Motion.code (load d) [(true,false)] = wire d := by
  have h : (device d).delayed := fun _ _ => rfl
  have w : (device d).run (wire d) = wire d := (device d).fixed h
  rw [device,Machine.combine,MotionDriver.emit_ok,Machine.combine,Adapter.feed_run,
    Machine.combine,MotionDriver.leave_ok,MotionDriver.emit_ok] at w
  exact w

theorem top (d : Nat) : land d 0=true := rfl

def Ready (x : Row) (j : Int) (d : Nat) := Left x j (wire d)
def nor (p q : Bool) := !(p || q)
def value (x : Row) (j : Int) := nor (x (j+1)) (x (j+2))
def duration (d : Nat) := 15+10*(14+d)+8
theorem clock (d : Nat) : duration d=163+10*d := by unfold duration; omega

variable {x : Row} {j : Int} {d : Nat}

theorem Ready.issue (h : Ready x j d) :
    Left (step x) j (load d) ∧ step x (j+1)=value x j := by
  rw [Ready,←fixed] at h
  have e : x j=true := h.head
  constructor
  · exact h.next (fun p => by rw [e] at p;contradiction)
  rw [step,Int.add_sub_cancel,e,show j+1+1=j+2 by omega,localRule,value,nor]
  simp

theorem Ready.depart (h : Ready x j d) :
    Left (run x 15) (j-14) (path d) ∧ Out (run x 15) (j-14) (value x j) := by
  rw [show 15=1+14 by rfl,run_add,←h.issue.2]
  exact transmit h.issue.1

theorem Ready.travel (h : Ready x j d) (i : Nat) (hi : i<14+d) :
    run x (15+(10*i+2)) (j-14+↑i+1)=value x j := by
  obtain ⟨l,r⟩ := h.depart
  rw [path,show 14+d=14+d-i+i by omega,ReturnMemory.departing_add] at l
  have s := r.advance l (ReturnMemory.departing_head (top d) _)
  rw [show 14+d-i=14+d-i-1+1 by omega,departing] at s
  rw [run_add,run_add]
  exact s.2.value s.1

theorem Ready.arrive (h : Ready x j d) :
    let y := run x (15+10*(14+d))
    Left y (j+↑d) (land d) ∧ Out y (j+↑d) (value x j) := by
  have a := h.depart.2.advance (k:=14+d) h.depart.1 (top d)
  rwa [←run_add,show j-14+↑(14+d)=j+↑d by omega] at a

theorem Ready.next (h : Ready x j d) :
    Ready (run x (duration d)) (j+↑d) d ∧
    run x (duration d) (j+↑d+1)=value x j := by
  have z := deliver h.arrive.1 h.arrive.2
  rw [duration,run_add]
  exact ⟨z.1,z.2.1⟩

def epoch (x : Row) (d k : Nat) := run x (k*duration d)
def origin (j : Int) (d k : Nat) := j+↑(k*d)
def old (x : Row) (j : Int) (d k : Nat) := epoch x d k (origin j d k+1)
def fresh (x : Row) (j : Int) (d k : Nat) := epoch x d k (origin j d k+2)

theorem Ready.all (h : Ready x j d) (k : Nat) :
    Ready (epoch x d k) (origin j d k) d := by
  induction k with
  | zero => simpa [epoch,origin,run] using h
  | succ k ih =>
    rw [epoch,Nat.succ_mul,run_add,origin,Nat.succ_mul,Int.natCast_add,←Int.add_assoc]
    exact ih.next.1

theorem Ready.gate (h : Ready x j d) (k : Nat) :
    run x (k*duration d+1) (origin j d k+1)=nor (old x j d k) (fresh x j d k) ∧
    old x j d (k+1)=nor (old x j d k) (fresh x j d k) := by
  constructor
  · rw [run_add];exact (h.all k).issue.2
  rw [old,epoch,origin,Nat.succ_mul,run_add,Nat.succ_mul,Int.natCast_add,←Int.add_assoc]
  exact (h.all k).next.2

def seed (d a : Nat) : Row := fun i =>
  if i≤0 then wire d (-i).toNat else a.testBit (i-1).toNat

theorem prepared (d a : Nat) : Ready (seed d a) 0 d := by
  intro i
  rw [seed,if_pos (by omega),show (-(0-↑i:Int)).toNat=i by omega]

theorem initial (d a : Nat) : Suffix (seed d a) 1 a := by
  intro i
  rw [seed,if_neg (by omega),show (1+↑i-1:Int).toNat=i by omega]

theorem tail (d : Nat) :
    ∃ u k : Nat, 0<k ∧ u+k≤(device d).state.count ∧ ∀ a : Nat,
      (∀ i≤-(u:Int), seed d a (i-k)=seed d a i) ∧
      ∀ i : Int, i≥2+↑a.log2 → seed d a i=false := by
  obtain ⟨u,k,pos,bnd,h⟩ := (device d).periodic
  refine ⟨u,k,pos,bnd,fun a => ⟨?_,?_⟩⟩
  · intro i hi
    rw [seed,seed,if_pos (by omega),if_pos (by omega),
      show (-(i-↑k)).toNat=(-i).toNat+k by omega]
    exact h _ (by omega)
  intro i hi
  rw [seed,if_neg (by omega)]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le Nat.lt_log2_self
    (Nat.pow_le_pow_right (show 0<2 by decide) (by omega)))

end Rule30.Quad.Radial
