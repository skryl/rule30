import Rule30.Cascade

/-! A faster upper bound on periods in the frame moving right.
If the upper half-line already repeats after an even p, the next
three rays repeat after 4p. The two following bits may each toggle.
For the third bit, the XOR of its four p-spaced samples is constant
or alternates. Even p forces the return. -/
namespace Rule30.TrackLyric.Three
open Cascade (frame update)
set_option Elab.async false
set_option maxHeartbeats 700000

private theorem xorSame (a b c : Bool) : ((a ^^ c) ^^ (b ^^ c))=(a ^^ b) := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem cancel (a b c : Bool) (h : (a ^^ b)=(b ^^ c)) : a=c := by
  cases a <;> cases b <;> cases c <;> first | rfl | contradiction

private theorem delta (x z : Nat → Bool) (p : Nat)
    (rule : ∀t,x (t+1)=(x t ^^ z t)) (period : ∀t,z (t+p)=z t) (t : Nat) :
    (x t ^^ x (t+p))=(x 0 ^^ x p) := by
  induction t with
  | zero => rw [Nat.zero_add]
  | succ t ih =>
    rw [show t+1+p=t+p+1 by omega,rule t,rule (t+p),period,xorSame,ih]

private theorem pair (a b c d f : Bool) :
    ((a ^^ (c || f)) ^^ (b ^^ (d || f)))=((a ^^ b) ^^ ((c ^^ d) && !f)) := by
  decide +revert +kernel

private theorem turn (a b c d e : Bool) :
    ((a ^^ (e && !c)) ^^ (b ^^ (e && !d)))=((a ^^ b) ^^ (e && (c ^^ d))) := by
  decide +revert +kernel

private theorem twice (x : Nat → Bool) (b : Bool) (h : ∀t,x (t+1)=(x t ^^ b)) (t k : Nat) :
    x (t+2*k)=x t := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show t+2*(k+1)=t+2*k+1+1 by omega,h,h,ih]
    cases x t <;> cases b <;> rfl

theorem third (x y z u v : Nat → Bool) (p : Nat) (even : p%2=0)
    (a : ∀t,x (t+1)=(x t ^^ u t)) (b : ∀t,y (t+1)=(y t ^^ (x t || v t)))
    (c : ∀t,z (t+1)=(z t ^^ (y t || x t)))
    (d : ∀t,u (t+p)=u t) (e : ∀t,v (t+p)=v t) (t : Nat) :
    z (t+4*p)=z t := by
  have dx := delta x u p a d
  have two (s : Nat) : x (s+2*p)=x s := by
    rw [show s+2*p=s+p+p by omega,Cascade.toggle_period x u p a d]
  have full (s : Nat) : (x (s+2*p) || v (s+2*p))=(x s || v s) := by
    rw [two,show s+2*p=s+p+p by omega,e,e]
  have dy := delta y (fun s => x s || v s) (2*p) b full
  let q := fun s => z s ^^ z (s+2*p)
  let r := fun s => q s ^^ q (s+p)
  have diff (s : Nat) : q (s+1)=(q s ^^ ((y 0 ^^ y (2*p)) && !x s)) := by
    unfold q
    rw [show s+1+2*p=s+2*p+1 by omega,c,c,two,pair,dy]
  have toggle (s : Nat) :
      r (s+1)=(r s ^^ ((y 0 ^^ y (2*p)) && (x 0 ^^ x p))) := by
    unfold r
    rw [show s+1+p=s+p+1 by omega,diff,diff,turn,dx]
  have w := twice r _ toggle t (p/2)
  rw [show 2*(p/2)=p by omega] at w
  have eq : q (t+p+p)=q t := (cancel _ _ _ (Eq.symm w)).symm
  unfold q at eq
  rw [show t+p+p=t+2*p by omega,show t+2*p+2*p=t+4*p by omega] at eq
  exact (cancel _ _ _ eq.symm).symm

def Repeats (x : Row) (b : Int) (n p : Nat) :=
  ∀t : Nat,∀j : Int,j<n → frame x b (t+p) j=frame x b t j

theorem three {x : Row} {b : Int} {n p : Nat} (h : Repeats x b n p) (even : p%2=0) :
    Repeats x b (n+3) (4*p) := by
  let f := fun j t => frame x b t j
  have u (j : Int) (l : j<n) (t : Nat) : f j (t+p)=f j t := h t j l
  have a (t : Nat) : f n (t+1)=(f n t ^^ (f (n-1) t || f (n-2) t)) := update x b t n
  have d (t : Nat) : (f (n-1) (t+p) || f (n-2) (t+p))=(f (n-1) t || f (n-2) t) := by
    rw [u _ (by omega),u _ (by omega)]
  have first (t : Nat) : f n (t+p+p)=f n t :=
    Cascade.toggle_period (f n) _ p a d t
  have second (t : Nat) : f (n+1) (t+1)=(f (n+1) t ^^ (f n t || f (n-1) t)) := by
    unfold f
    rw [update,show (n:Int)+1-1=↑n by omega,show (n:Int)+1-2=↑n-1 by omega]
  have last (t : Nat) : f (n+2) (t+1)=(f (n+2) t ^^ (f (n+1) t || f n t)) := by
    unfold f
    rw [update,show (n:Int)+2-1=↑n+1 by omega,show (n:Int)+2-2=↑n by omega]
  intro t j k
  change f j (t+4*p)=f j t
  by_cases s : j<n
  · rw [show t+4*p=t+p+p+p+p by omega,u j s,u j s,u j s,u j s]
  rcases (show j=n ∨ j=(n:Int)+1 ∨ j=(n:Int)+2 by omega) with rfl|rfl|rfl
  · rw [show t+4*p=t+p+p+p+p by omega,first,first]
  · rw [show t+4*p=t+(p+p)+(p+p) by omega]
    apply Cascade.toggle_period (f (n+1)) (fun s => f n s || f (n-1) s) (p+p) second
    intro s
    rw [←Nat.add_assoc,first,u _ (by omega),u _ (by omega)]
  exact third (f n) (f (n+1)) (f (n+2)) _ (f (n-1)) p even a second last d (u _ (by omega)) t

theorem blank {x : Row} {b : Int} (h : ∀i,b<i → x i=false) (m : Nat) :
    Repeats x b (3*m) (2^(2*m+1)) := by
  induction m with
  | zero =>
    intro t j l
    rw [Cascade.ahead x b h _ _ (by omega),Cascade.ahead x b h _ _ (by omega)]
  | succ m ih =>
    rw [Nat.mul_succ,show 2*(m+1)+1=2+(2*m+1) by omega,Nat.pow_add]
    exact three ih (by rw [Nat.pow_succ];omega)

end Rule30.TrackLyric.Three
