import Rule30.TransitSenseMoment

/-!
Translate moments to finite receiver patches. The program resides
strictly to the left of the input, so it can neither modify the source
nor affect how the data is encoded. Odd cells between source and output
hold the program. The other intermediate cells start blank.
-/
namespace Rule30.Transit.Sense
open Arithmetic
open Time (Line)
open Ruler (frame)
open Integrals (cube flip)

def patch (x : Row) (a : Int) (d : Nat) (y : Tape) (z : Bool) (k : Nat) : Row :=
  fun j => if a ≤ j then frame x k j else
    if a-↑(2*d) < j then (if (a-j).toNat % 2 = 1 then y (a-j).toNat else false)
    else if a-↑(2*d) = j then z else false

/-- The output is one literal cell, as a function of the input phase. -/
def output (x : Row) (a : Int) (d : Nat) (y : Tape) (z : Bool) (t : Nat) : Line :=
  fun k => frame (patch x a d y z k) t (a-↑(2*d))

variable {x : Row} {a : Int} {d j n : Nat}

theorem unaltered (x : Row) (a : Int) (d : Nat) (y : Tape) (z : Bool) (k t : Nat) :
    ∀ i ≥ a, frame (patch x a d y z k) t i = frame x (k+t) i := by
  rw [Ruler.add]
  exact Ruler.same (fun i hi => by simp only [patch,if_pos hi]) _

theorem outside (x : Row) (a : Int) (d : Nat) (y : Tape) (z : Bool) (k : Nat)
    {b : Int} (right : ∀ i>b, x i=false) :
    ∀ i, i<a-↑(2*d) ∨ max b a<i → patch x a d y z k i=false := by
  intro i hi
  by_cases lt : i<a-↑(2*d)
  · rw [patch,if_neg (show ¬a≤i by omega),if_neg (show ¬a-↑(2*d)<i by omega),
      if_neg (show a-↑(2*d)≠i by omega)]
  rw [patch,if_pos (show a≤i by omega),frame,show i+↑k=b+↑k-(b-i) by omega]
  exact Cascade.ahead x b right k (b-i) (by omega)

theorem toggle (x : Row) (a : Int) {d : Nat} (pos : 0<d)
    (y : Tape) (z : Bool) (t k : Nat) :
    output x a d y z t k = (z ^^ output x a d y false t k) := by
  cases z with
  | false => simp
  | true =>
    have m : Rightmost (patch x a d y true k) (patch x a d y false k) (a-↑(2*d)) := by
      constructor
      · simp only [patch,if_neg (show ¬a≤a-↑(2*d) by omega),
          if_neg (Int.lt_irrefl _),if_pos rfl]
        decide
      intro i hi
      simp only [patch,if_pos hi]
    have v : ∀ b c : Bool, b≠c → b=(true ^^ c) := by decide
    exact v _ _ (Ruler.front m t).1

def inside (b : Bool) (y : Tape) : Tape :=
  fun i => if i=0 then b else if i%2=1 then y i else false

theorem inside_flip (b : Bool) (y : Tape) (i : Nat) :
    inside b (flip y (0+2*i+1)) = flip (inside b y) (0+2*i+1) := by
  funext j
  by_cases e : j=0+2*i+1
  · simp [inside,Integrals.flip,e,show (2*i+1)%2=1 by omega]
  simp only [inside,Integrals.flip,if_neg e]

theorem cube_inside (b : Bool) (y : Tape) (d : Nat) (f : Tape → Bool) :
    cube 0 d (fun w => f (inside b w)) y = cube 0 d f (inside b y) := by
  induction d generalizing f with
  | zero => rfl
  | succ d ih =>
    rw [cube,cube,← ih]
    simp only [inside_flip]

theorem controls (x : Row) (a : Int) (d : Nat) (y : Tape) (z : Bool) (k t : Nat) :
    trace (patch x a d y z k) a t = trace (frame x k) a t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [trace,trace,ih]
    have u := unaltered x a d y z k t
    rw [Ruler.add] at u
    have e (i : Int) (hi : i<0) :
        Cascade.frame (patch x a d y z k) a t i = Cascade.frame (frame x k) a t i := by
      unfold Cascade.frame
      rw [show a+↑t-i=a-i+↑t by omega]
      exact u (a-i) (by omega)
    rw [edge,edge,e _ (by decide),e _ (by decide)]

theorem loaded (x : Row) (a : Int) (d : Nat) (y : Tape) (k : Nat) :
    Agree (2*d+1) (inside (frame x k a) y) (strip (patch x a d y false k) a 0) := by
  intro i hi
  simp only [strip,Cascade.frame,run,Int.ofNat_zero,Int.add_zero,patch,inside]
  by_cases z : i=0
  · simp [z]
  rw [if_neg z,if_neg (show ¬a≤a-↑i by omega)]
  by_cases e : i=2*d
  · rw [if_neg (show ¬a-↑(2*d)<a-↑i by omega),if_neg (show i%2≠1 by omega)]
    simp
  rw [if_pos (show a-↑(2*d)<a-↑i by omega),show (a-(a-↑i)).toNat=i by omega]

theorem observe (x : Row) (a : Int) (d : Nat) (y : Tape) (k t : Nat) :
    output x a d y false t k =
      scan (trace (frame x k) a t) (inside (frame x k a) y) (0+2*d) := by
  rw [← controls x a d y false k t,(packet _).preserve (loaded x a d y k) _ (by omega),
    physical,output,strip,Cascade.frame,frame]
  congr 1
  omega

theorem response (x : Row) (a : Int) {d : Nat} (pos : 0<d) (k t : Nat) :
    cube 0 d (fun y => output x a d y true t k) (fun _ => false) =
      moment (frame x k) a (inside (frame x k a) (fun _ => false)) d t := by
  simp only [moment,Integrals.read,← cube_inside,toggle x a pos _ true,
    Bool.true_xor,observe]

theorem mixed (x : Row) (a : Int) {d j n : Nat} (pos : 0<d) (eq : d+(j+1)=2^n) :
    (fun k => cube 0 d (fun y => output x a d y true (2^n) k) (fun _ => false)) =
      Time.diff (Time.change (signal x a)) j := by
  funext k
  rw [response _ _ pos]
  exact derivative rfl pos eq

end Rule30.Transit.Sense
