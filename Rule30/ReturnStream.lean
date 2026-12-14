import Rule30.ReturnPeriodic

/-!
Infinite schedules may have unbounded excursion distances. This file
constructs a single orbit for each schedule. Unlike the fixed cyclic
program, the resulting left half-line has no periodicity hypothesis
or conclusion.
-/
namespace Rule30.Reflect.Stream
open Motion ReturnMemory MotionDriver
open FastReturn (Agree)
open FiniteDriver (Machine)

abbrev Schedule := Nat → Cmd

def tail (s : Schedule) : Schedule := fun i => s (i+1)

private theorem causal (f : Machine) (d : f.delayed) {y z : Tape} {k : Nat}
    (h : Agree y z k) : Agree (f.run y) (f.run z) (k+1) := by
  intro i hi
  have m (j : Nat) (hj : j≤k) : f.history y j=f.history z j := by
    induction j with
    | zero => rfl
    | succ j ih => rw [Machine.history,Machine.history,h _ (by omega),ih (by omega)]
  rw [Machine.run,Machine.run,m _ (by omega)]
  exact (d _ _).trans (d _ _).symm

private theorem agrees {y z : Tape} {k : Nat} (h : Agree y z k) (c : Cmd) :
    Agree (c.load y) (c.load z) (k+1) := by
  have p := causal _ (delayed c []) h
  rw [build_ok,build_ok,program,program,program,program] at p
  exact p

def approximation : Nat → Schedule → Tape
  | 0,_ => fun _ => false
  | n+1,s => (s 0).load (approximation n (tail s))

theorem stable (n m : Nat) (s : Schedule) :
    Agree (approximation n s) (approximation (n+m) s) n := by
  induction n generalizing s with
  | zero => intro i hi;omega
  | succ n ih =>
    rw [Nat.succ_add,approximation,approximation]
    exact agrees (ih _) _

def controller (s : Schedule) : Tape := fun i => approximation (i+1) s i

theorem close (n : Nat) (s : Schedule) : Agree (controller s) (approximation n s) n := by
  intro i hi
  have p := stable (i+1) (n-(i+1)) s i (by omega)
  rw [Nat.add_sub_of_le (by omega : i+1≤n)] at p
  exact p

theorem unroll (s : Schedule) : controller s=(s 0).load (controller (tail s)) := by
  funext i
  exact ((agrees (close i (tail s)) (s 0)) i (by omega)).symm

def seed (s : Schedule) (b : Bool) : Row := fun i =>
  if i≤8 then reverseAt (controller s) (8-i).toNat
  else if i≤21 then RightMemory.payload (!b) (i-8) else false

theorem prepared (s : Schedule) (b : Bool) :
    Live (run (seed s b) 20) 0 b (controller s) := by
  have p : Left (seed s b) 8 (reverseAt (controller s)) := by
    intro i
    rw [seed,if_pos (by omega : 8-(i:Int)≤8)]
    congr 1
    omega
  have q : Out (seed s b) 8 (!b) := by
    apply ReturnMemory.start
    intro i lo hi
    rw [seed,if_neg (by omega : ¬(8:Int)+i≤8),if_pos (by omega : (8:Int)+i≤21),
      show (8:Int)+i-8=i by omega]
  have v := q.bend p
  rw [Int.sub_self,Bool.not_not] at v
  exact ⟨v.1,v.2⟩

def time (s : Schedule) : Nat → Nat
  | 0 => 20
  | n+1 => time s n+(s n).ticks

def state (s : Schedule) (b : Bool) : Nat → Bool
  | 0 => b
  | n+1 => (s n).act (state s b n)

def rest (s : Schedule) (n : Nat) : Schedule := fun i => s (n+i)

theorem unfold_at (s : Schedule) (n : Nat) :
    controller (rest s n)=(s n).load (controller (rest s (n+1))) := by
  have e : tail (rest s n)=rest s (n+1) := by
    funext i
    simp only [tail,rest,show n+(i+1)=n+1+i by omega]
  rw [unroll,e]
  rfl

theorem forever (s : Schedule) (b : Bool) (n : Nat) :
    Live (run (seed s b) (time s n)) 0 (state s b n) (controller (rest s n)) := by
  induction n with
  | zero =>
    have e : rest s 0=s := by funext i;simp [rest]
    rw [e]
    exact prepared s b
  | succ n ih =>
    rw [unfold_at] at ih
    rw [time,run_add,state]
    exact ih.next

def expanding : Schedule := fun n => ⟨.hold,n⟩

theorem retained (n : Nat) (b : Bool) : state expanding b n=b := by
  induction n with
  | zero => rfl
  | succ n ih => rw [state,ih];exact Gate.holds b

/-- A single raw input bit is sampled at unbounded distances and comes
back to the same site on every successive trip. -/
theorem ever_farther (b : Bool) (n : Nat) :
    seed expanding b 11=b ∧
    run (seed expanding b) (time expanding n) 1=b ∧
    run (seed expanding b) (time expanding n+(179+60*n)) (6*(n:Int)+1)=b ∧
    run (seed expanding b) (time expanding n+(179+70*n)) 1=b := by
  have p := forever expanding b n
  rw [unfold_at,retained] at p
  have e : (expanding n).clock=179+60*n := by
    change 9+10*(15+6*n)+20=179+60*n
    omega
  have f : (expanding n).ticks=179+70*n := by
    rw [Cmd.ticks,e];change _+10*n=_;omega
  refine ⟨by cases b <;> rfl,p.read,?_,?_⟩
  · rw [←e,run_add]
    have h := p.bend.read
    rw [Int.zero_add] at h
    exact h.trans (Gate.holds _)
  rw [←f,run_add]
  exact p.next.read.trans (Gate.holds _)

end Rule30.Reflect.Stream
