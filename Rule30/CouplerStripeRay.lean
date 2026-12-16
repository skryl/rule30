import Rule30.CouplerStripeCover

/-! The frame moving one cell east per tick, at the speed of the queue.
On a finite blank-ended strip the stride action returns in a power of two. -/
namespace Rule30.Coupler.Stripe
open Center.Reverse (word short)
open Center (word_bit)
set_option maxRecDepth 8192
set_option maxHeartbeats 460000
set_option Elab.async false

variable {x y z : Row} {a b i : Int} {m n t : Nat}

def offset (x : Row) (d : Int) : Row := fun i => x (i+d)
def ray (x : Row) (t : Nat) := offset (run x t) t

theorem offsetRun (x : Row) (d : Int) (t : Nat) :
    run (offset x d) t=offset (run x t) d := by
  induction t with
  | zero => rfl
  | succ t ih =>
    funext i
    rw [run,ih,offset,run,step,step,offset,offset,offset]
    congr 2 <;> omega

theorem atZero (x : Row) : ray x 0=x := by
  funext i
  simp [ray,offset,run]

theorem onRay (x : Row) (t : Nat) (i : Int) :
    ray x (t+1) i=localRule (ray x t i) (ray x t (i+1)) (ray x t (i+2)) := by
  simp only [ray,offset,run,step]
  congr 2 <;> omega

theorem rayAdd (x : Row) (t n : Nat) : ray x (t+n)=ray (ray x t) n := by
  funext i
  rw [ray,ray,ray,offsetRun,offset,offset,offset,run_add]
  congr 1;omega

theorem cone (e : Match x y a (m+2*t)) : Match (ray x t) (ray y t) a m := by
  induction t generalizing m with
  | zero => simpa only [atZero,Nat.mul_zero,Nat.add_zero] using e
  | succ t ih =>
    have r := ih (m:=m+2) (fun j f g => e j f (by omega))
    intro i l b
    rw [onRay,onRay,r i l (by omega),r _ (by omega) (by omega),r _ (by omega) (by omega)]

theorem rayTail (h : Tail x y a) (t : Nat) : Tail (ray x t) (ray y t) a :=
  fun i b => cone (a:=i) (m:=1) (fun j l _ => h j (by omega)) i (by omega) (by omega)

theorem difference (h : Tail x y (a+1)) (t : Nat) :
    (ray x t a ^^ ray y t a)=(x a ^^ y a) := by
  induction t with
  | zero => rw [atZero,atZero]
  | succ t ih =>
    rw [onRay,onRay,rayTail h t (a+1) (by omega),rayTail h t (a+2) (by omega),←ih]
    exact (show ∀p q b c : Bool, (localRule p b c ^^ localRule q b c)=(p ^^ q)
      by decide) _ _ _ _

def blank : Row := fun _ => false

theorem finiteRay (h : Tail x blank (a+↑m)) (t : Nat) :
    Tail (ray x (2^m*t)) x a := by
  induction m generalizing a with
  | zero =>
    have b : ray blank (2^0*t)=blank := by
      generalize 2^0*t=n
      induction n with
      | zero => rw [atZero]
      | succ n ih =>
        funext i
        rw [onRay,ih]
        rfl
    rw [Int.natCast_zero,Int.add_zero] at h
    intro i l
    rw [rayTail h _ _ l,b,h _ l]
  | succ m ih =>
    let p := 2^m*t
    have r : Tail (ray x p) x (a+1) := ih (a:=a+1) (by
      rw [show a+1+↑m=a+↑(m+1:Nat) by omega];exact h)
    rw [Nat.pow_succ,Nat.mul_two,Nat.add_mul,rayAdd]
    intro i l
    by_cases j : i=a
    · subst i
      exact (show ∀u v w : Bool, (u ^^ v)=(v ^^ w) → u=w by decide)
        _ _ _ (difference r p)
    exact (rayTail r p i (by omega)).trans (r i (by omega))

end Rule30.Coupler.Stripe
