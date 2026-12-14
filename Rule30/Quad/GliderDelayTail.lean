import Rule30.Quad.GliderDelayProgram

/-!
A uniform receiver for all levels has a left period depending on
the length and requested weight. A one-tick inverse scan has only
four possible pairs, so some pair repeats within five copies of the
current spatial period.
-/
namespace Rule30.Quad.Glider.Delay
open Ruler

def Tail (x : Row) (a p : Int) := ∀ j≤a,x (j-p)=x j

variable {x : Row} {a b p q : Int}

private theorem multiple (h : Tail x a p) (pos : 0<p) (n : Nat) :
    Tail x a (↑n*p) := by
  induction n with
  | zero => simp [Tail]
  | succ n ih =>
    intro j hj
    have lo : 0≤(n:Int)*p := Int.mul_nonneg (by omega) (by omega)
    rw [Int.natCast_succ,Int.add_mul,Int.one_mul,←Int.sub_sub,h _ (by omega),ih j hj]

private def pair (x : Row) (j : Int) := (x j,x (j+1))

private theorem lock (h : Tail (frame x 1) a p) (hi : b≤a)
    (matchAt : pair x (b-p)=pair x b) : Tail x b p := by
  have prev (i : Int) : x (i-1)=localRule (frame x 1 (i-1)) (x i) (x (i+1)) := by
    rw [Courier.tick,show i-1+1=i by omega,show i-1+2=i+1 by omega,Courier.cancel]
  have down (n : Nat) : pair x (b-↑n-p)=pair x (b-↑n) := by
    induction n with
    | zero => simpa only [Int.natCast_zero,Int.sub_zero] using matchAt
    | succ n ih =>
      let j := b-↑n
      change pair x (j-p)=pair x j at ih
      have f : x (j-p)=x j := congrArg Prod.fst ih
      have s : x (j-p+1)=x (j+1) := congrArg Prod.snd ih
      rw [show b-↑(n+1:Nat)=j-1 by unfold j;omega,show j-1-p=j-p-1 by omega,
        pair,pair,Int.sub_add_cancel,Int.sub_add_cancel,prev (j-p),prev j,
        show j-p-1=j-1-p by omega,h (j-1) (by unfold j;omega),f,s]
  intro j hj
  have e := down (b-j).toNat
  rw [show b-↑(b-j).toNat=j by omega] at e
  exact congrArg Prod.fst e

private theorem pigeon (a b c d e : Bool × Bool) :
    a=b ∨ a=c ∨ a=d ∨ a=e ∨ b=c ∨ b=d ∨ b=e ∨ c=d ∨ c=e ∨ d=e := by
  cases a;cases b;cases c;cases d;cases e
  decide +revert +kernel

/-- Twelve is a convenient common multiple of the four possible
cycle lengths. -/
theorem previous (h : Tail (frame x 1) a p) (pos : 0<p) : Tail x (a-4*p) (12*p) := by
  have finish (b q : Int) (n : Nat) (gap : (n:Int)*q=12*p) (qp : 0<q)
      (lo : a-4*p≤b) (hi : b≤a) (e : pair x (b-q)=pair x b)
      (periodic : Tail (frame x 1) a q) : Tail x (a-4*p) (12*p) := by
    rw [←gap]
    exact fun j hj => multiple (lock periodic hi e) qp n j (by omega)
  have two : Tail (frame x 1) a (2*p) := multiple h pos 2
  have three : Tail (frame x 1) a (3*p) := multiple h pos 3
  have four : Tail (frame x 1) a (4*p) := multiple h pos 4
  rcases pigeon (pair x a) (pair x (a-p)) (pair x (a-2*p))
      (pair x (a-3*p)) (pair x (a-4*p)) with e|e|e|e|e|e|e|e|e|e
  · exact finish a p 12 (by omega) pos (by omega) (by omega) e.symm h
  · exact finish a (2*p) 6 (by omega) (by omega) (by omega) (by omega) e.symm two
  · exact finish a (3*p) 4 (by omega) (by omega) (by omega) (by omega) e.symm three
  · exact finish a (4*p) 3 (by omega) (by omega) (by omega) (by omega) e.symm four
  · exact finish (a-p) p 12 (by omega) pos (by omega) (by omega)
      (by rw [show a-p-p=a-2*p by omega];exact e.symm) h
  · exact finish (a-p) (2*p) 6 (by omega) (by omega) (by omega) (by omega)
      (by rw [show a-p-2*p=a-3*p by omega];exact e.symm) two
  · exact finish (a-p) (3*p) 4 (by omega) (by omega) (by omega) (by omega)
      (by rw [show a-p-3*p=a-4*p by omega];exact e.symm) three
  · exact finish (a-2*p) p 12 (by omega) pos (by omega) (by omega)
      (by rw [show a-2*p-p=a-3*p by omega];exact e.symm) h
  · exact finish (a-2*p) (2*p) 6 (by omega) (by omega) (by omega) (by omega)
      (by rw [show a-2*p-2*p=a-4*p by omega];exact e.symm) two
  · exact finish (a-3*p) p 12 (by omega) pos (by omega) (by omega)
      (by rw [show a-3*p-p=a-4*p by omega];exact e.symm) h

theorem pullPeriod (t : Nat) (h : Tail (frame x t) (-1) 1) :
    Tail x (-(12^t)) (12^t) := by
  induction t generalizing x with
  | zero =>
    rw [origin] at h
    simpa using h
  | succ t ih =>
    rw [show t+1=1+t by omega,add] at h
    have p : 0<(12:Int)^t := Int.pow_pos (by decide)
    have q := previous (ih h) p
    rw [Int.pow_succ]
    intro j hj
    rw [show (12:Int)^t*12=12*12^t by omega]
    exact q _ (by omega)

def stock (n k : Nat) := Courier.rewind ground Hidden.blank 0 (target n k)

theorem equivalent (n k B : Nat) : config n k B false (stock n k)=stock n k := by
  have e : cell B false=Hidden.blank := by funext j;simp [cell,Hidden.blank]
  funext j
  rw [config,prepare,e]
  split <;> rfl

theorem left (w : List Bool) (k : Nat) :
    Tail (start w (stock w.length k)) (-(12^target w.length k)) (12^target w.length k) := by
  have periodic : Tail (stock w.length k) (-(12^target w.length k)) (12^target w.length k) := by
    apply pullPeriod
    intro i hi
    rw [stock,Courier.rewind_low _ _ _ _ _ (by omega),Courier.rewind_low _ _ _ _ _ (by omega)]
    rfl
  have p : 0<(12:Int)^target w.length k := Int.pow_pos (by decide)
  intro j hj
  rw [start,start,if_pos (by omega),if_pos (by omega)]
  exact periodic j hj

end Rule30.Quad.Glider.Delay
