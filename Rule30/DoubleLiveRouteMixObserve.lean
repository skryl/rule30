import Rule30.DoubleLiveRouteMixScan

/-!
A computational observer with the capacity, the number of labels
and the initial label. It does not receive the operand or program.
Both targets come from the physical header. A site-one tap on the
scan supplies the choice and determines the next displacement.
-/
namespace Rule30.Two.Mix
open Quotient

def leading (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => if f 0 then leading (fun i => f (i+1)) n+1 else 0

theorem leading_eq (f : Nat → Bool) {x n : Nat} (l : x≤n)
    (h : ∀ i≤x, f i=decide (0<x-i)) : leading f n=x := by
  induction n generalizing f x with
  | zero => exact (by rw [leading];omega)
  | succ n ih =>
    cases x with
    | zero => rw [leading,h 0 (by omega)];rfl
    | succ x =>
      rw [leading,h 0 (by omega),if_pos (by simp)]
      congr 1
      exact ih _ (by omega) (fun i u => by rw [h (i+1) (by omega)];simp)

variable {count m n t r x : Nat} {p : Program (Fin count)} {z : Row}
  {q : Fin count} {u : Order (Fin count)}

def active (count m t r : Nat) (z : Row) :=
  leading (fun i => Scale.Stripes.positive (run z (xTime count m t r i))) (width m)

def scratch (count m t r d rem : Nat) (z : Row) :=
  leading (fun i => Scale.Stripes.positive (run z (yTime count m t r d rem i))) (width m)

theorem At.small (w : At m n x r) : x<width m := by
  have g := Nat.le_mul_of_pos_left x (positive m r)
  rw [w.amount] at g
  have := room w.fit
  have : 0<stretch m := positive _ _
  omega

theorem Ready.active (b : Ready p m n z) (g : t<horizon count m) (w : At m n x r) :
    Mix.active count m t r z=x :=
  leading_eq _ (Nat.le_of_lt w.small) (fun _ l => b.x_test g w l)

theorem Ready.scratch (b : Ready p m n z) (g : t<horizon count m) (w : At m n x r)
    (d : Nat) : Mix.scratch count m t r d (x%(d+1)) z=x/(d+1) :=
  leading_eq _ (Nat.le_trans (Nat.div_le_self _ _) (Nat.le_of_lt w.small))
    (fun _ l => b.y_test g w d l)

def shift (r x d : Nat) (ok : Bool) :=
  if x=0 then r else if ok then (if d=1 then r+1 else r-1) else r

def pick (m t : Nat) (z : Row) (q : Fin count) (r x : Nat)
    (op : Option (Order (Fin count))) : Fin count × Nat :=
  match op with
  | none => (q,r)
  | some u =>
    let ok := branch r u.d (run z (xTime count m t r x))
    (choose q (run z (launch m t q)) ok,shift r x u.d ok)

def observe (m t : Nat) (z : Row) (s : Fin count × Nat) : Fin count × Nat :=
  pick m t z s.1 s.2 (active count m t s.2 z)
    (decode s.1 (run z (launch m t s.1)))

def trace (m : Nat) (z : Row) (q : Fin count) : Nat → Fin count × Nat
  | 0 => (q,m.log2)
  | t+1 => observe m t z (trace m z q t)

theorem Ready.observe (b : Ready p m n z) (a : Mixed p)
    (g : t<horizon count m) (w : At m n x r) (q : Fin count) :
    Mix.observe m t z (q,r)=((next p (q,x)).1,move r x (p q)) := by
  change pick m t z q r (Mix.active count m t r z)
    (decode q (run z (launch m t q)))=_
  rw [b.active g w,b.decoded a g]
  cases h : p q with
  | none => simp only [pick,next,h,move]
  | some u =>
    simp only [pick,xTime,w.amount,b.choice a g h w,b.chosen g h]
    have e : u.exit (u.accept x)=(next p (q,x)).1 := by
      simp only [next,h,Order.eval,Order.exit]
      split <;> rfl
    rw [e]
    rfl

theorem Ready.trace (b : Ready p m n z) (a : Mixed p)
    (g : t≤horizon count m) (q : Fin count) :
    Mix.trace m z q t=((state p q n t).1,index p q m n t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Mix.trace,ih (by omega),b.observe a g (a.indexed b.fit q t),state_next,index]

theorem Ready.configuration (b : Ready p m n z) (a : Mixed p)
    (g : t<horizon count m) (q : Fin count) :
    let s := Mix.trace m z q t
    Runs p (start (q,n)) (clock p (q,n) t)
      (start (s.1,Mix.active count m t s.2 z)) := by
  rw [b.trace a (Nat.le_of_lt g)]
  dsimp only
  rw [b.active g (a.indexed b.fit q t)]
  exact trajectory p (q,n) t

def sampled (m : Nat) (z : Row) (q : Fin count) :=
  ∃ t, t<horizon count m ∧
    Halve.alarm.fires (run z (launch m t (trace m z q t).1+59))

theorem Ready.correct (b : Ready p m n z) (a : Mixed p) (q : Fin count) :
    Halts (step (code p)) (stopped (code p)) (start (q,n)) ↔ sampled m z q := by
  rw [a.deadline b.fit]
  apply exists_congr
  intro t
  by_cases h : t<horizon count m
  · rw [b.trace a (Nat.le_of_lt h),b.halt h,done]
  simp [h]

end Rule30.Two.Mix
