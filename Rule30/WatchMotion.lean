import Rule30.WatchRelayPeriodic

/-!
Finite programs of two operations. A shift joins a specified block
on the left of the moving word. A pulse runs a Rule 30 tick in its
current frame. The controller is compiled from the end backwards.
-/
namespace Rule30.Watched.Control.Motion

open Store FeedRail

inductive Op where
  | push (width bits : Nat)
  | pulse (bit : Bool)
  deriving DecidableEq, Repr

abbrev Program := List Op

def prepend (n a x : Nat) := a%2^n+2^n*x

def Op.width : Op → Nat
  | .push n _ => n
  | .pulse _ => 0
def Op.time : Op → Nat
  | .push _ _ => 0
  | .pulse _ => 1
def Op.update : Op → Nat → Nat
  | .push n a,x => prepend n a x
  | .pulse c,x => tick c x
def Op.ok : Op → Nat → Bool
  | .push _ _,_ => true
  | .pulse c,x => c || !x.testBit 0
def Op.rail : Op → Rail → Rail
  | .push n a,p => FeedRail.insert n a p
  | .pulse c,p => shove p c

def width : Program → Nat
  | [] => 0
  | c::cs => c.width+width cs
def time : Program → Nat
  | [] => 0
  | c::cs => c.time+time cs
def result : Program → Nat → Nat
  | [],x => x
  | c::cs,x => result cs (c.update x)
def legal : Program → Nat → Bool
  | [],_ => true
  | c::cs,x => c.ok x && legal cs (c.update x)
def compile : Program → Rail → Rail
  | [],p => p
  | c::cs,p => c.rail (compile cs p)
def start (cs : Program) (p : Rail) (x : Nat) :=
  shift (width cs) (build (compile cs p) x)

theorem trim (n a x : Nat) : prepend n a x >>> n=x := by
  have h := Nat.mod_lt a (Nat.two_pow_pos n)
  rw [prepend,Nat.shiftRight_eq_div_pow,Nat.add_mul_div_left _ _ (Nat.two_pow_pos n),
    Nat.div_eq_of_lt h,Nat.zero_add]

theorem bottom (n a x : Nat) : Match (prepend n a x) a n := by
  have h : prepend n a x%2^n=a%2^n := by rw [prepend,Nat.add_mul_mod_self_left,Nat.mod_mod]
  intro i hi
  exact ((Match.same h) i hi).trans (initial _ _ i hi).symm

theorem combine {x y k : Nat} (m : x%2^k=y) (n a : Nat) :
    prepend n a x%2^(k+n)=prepend n a y := by
  rw [←m,prepend,prepend,Nat.add_comm k n,Nat.pow_add]
  have r : a%2^n+2^n*(x%2^k)<2^n*2^k := by
    have h := Nat.mod_lt a (Nat.two_pow_pos n)
    have f := Nat.mul_le_mul_left (2^n) (show x%2^k+1≤2^k from Nat.mod_lt _ (Nat.two_pow_pos k))
    rw [Nat.mul_add,Nat.mul_one] at f
    omega
  have h : a%2^n+2^n*x=a%2^n+2^n*(x%2^k)+2^n*2^k*(x/2^k) := by
    rw [Nat.add_assoc,Nat.mul_assoc,←Nat.left_distrib,Nat.mod_add_div]
  rw [h,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt r]

theorem Op.step {c : Op} {x : Nat} (a : c.ok x=true) (p : Rail) :
    run (shift c.width (build (c.rail p) x)) c.time=build p (c.update x) := by
  cases c with
  | push n b => exact FeedRail.place _ (bottom n b x) (trim n b x)
  | pulse b =>
    have e : b=false → x.testBit 0=false := by
      intro g
      simpa [ok,g] using a
    rw [width,shift_zero]
    exact (Gap.single _ _ _ e).eq

variable {cs : Program} {x : Nat}

theorem journey (h : legal cs x=true) (p : Rail) :
    run (start cs p x) (time cs)=build p (result cs x) := by
  induction cs generalizing x with
  | nil => exact congrArg (fun y => run y 0) (shift_zero _)
  | cons c cs ih =>
    rw [legal,Bool.and_eq_true] at h
    rw [start,width,time,compile,shifts,run_add,moved,c.step h.1]
    exact ih h.2

theorem join (xs ys : Program) (p : Rail) (x : Nat) :
    width (xs++ys)=width xs+width ys ∧ time (xs++ys)=time xs+time ys ∧
    compile (xs++ys) p=compile xs (compile ys p) ∧
    result (xs++ys) x=result ys (result xs x) ∧
    legal (xs++ys) x=(legal xs x && legal ys (result xs x)) := by
  induction xs generalizing x with
  | nil => simp [width,time,compile,result,legal]
  | cons c xs ih =>
    obtain ⟨a,b,d,e,f⟩ := ih (c.update x)
    simp only [List.cons_append,width,time,compile,result,legal,a,b,d,e,f,
      Nat.add_assoc,Bool.and_assoc,and_self]

theorem part (h : legal cs x=true) (ys : Program) (p : Rail) :
    run (start (cs++ys) p x) (time cs)=start ys p (result cs x) := by
  obtain ⟨a,_,d,_⟩ := join cs ys p x
  rw [start,a,d,shifts,moved,←start,journey h]
  rfl

end Rule30.Watched.Control.Motion
