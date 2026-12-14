import Rule30.WatchStaggerCode

/-!
A fifteen-cell wall generates 011011100 at site zero.
The monitored signal is again 01 at sites zero and one.
-/
namespace Rule30.Watched.Control.Fifteen

open Store

def clock (t : Nat) := (118:Nat).testBit (t%9)
def turn (w : Nat) := ((w >>> 1) &&& 255) ||| ((w &&& 1) <<< 8)
def inverse (p : Nat × Nat) := (turn p.1 ^^^ (p.1 ||| p.2), p.1)
def column : Nat → Nat × Nat
  | 0 => (118,80)
  | i+1 => inverse (column i)

def field (t : Nat) (i : Nat) : Pair :=
  ((column i).1.testBit (t%9),(column i).2.testBit (t%9))

def ground (t : Nat) : Rail := fun i => (field t i).1

theorem zero (t : Nat) : ground t 0=clock t := rfl

theorem period (t : Nat) : ground (t+9)=ground t := by
  funext i
  rw [ground,ground,field,field,show (t+9)%9=t%9 by omega]

theorem periodic (i : Nat) : column (i+15)=column i := by
  induction i with
  | zero => decide +kernel
  | succ i ih => rw [Nat.succ_add,column,ih,column]

private theorem bit (w t : Nat) :
    (turn w).testBit (t%9)=w.testBit ((t+1)%9) := by
  rw [turn,Nat.testBit_or,Nat.testBit_and,Nat.testBit_shiftRight,
    show 255=2^8-1 by decide,Nat.testBit_two_pow_sub_one,
    Nat.testBit_shiftLeft,Nat.testBit_and]
  by_cases h : t%9<8
  · simp [h,show ¬8≤t%9 by omega,show 1+t%9=(t+1)%9 by omega]
  simp [show t%9=8 by omega,show (t+1)%9=0 by omega]

theorem backward (t i : Nat) :
    field t (i+1)=push (ground (t+1) i) (field t i) := by
  simp only [field,column,inverse,Nat.testBit_xor,Nat.testBit_or,bit,
    ground,push,localRule]

/-- A prescribed left wall can be produced one step earlier, using
only its terminal values and the new command. -/
theorem restore (t : Nat) : shove (ground (t+1)) (clock t)=ground t := by
  have a : ∀ k : Fin 9,
      push (ground (k.val+1) 0) (clock k.val,false)=field k.val 1 := by decide +kernel
  have b := a ⟨t%9,by omega⟩
  simp only [clock,ground,field,Nat.mod_mod,show (t%9+1)%9=(t+1)%9 by omega] at b
  have m (i : Nat) : pairs (ground (t+1)) (clock t,false) (i+1)=field t (i+1) := by
    induction i with
    | zero => exact b
    | succ i ih => rw [pairs,backward t (i+1),ih]
  funext i
  cases i with
  | zero => rfl
  | succ i => exact congrArg Prod.fst (m i)

def window : Nat → Nat → List Bool
  | _,0 => []
  | t,n+1 => clock t::window (t+1) n

def bits (r : Nat) := window 0 (9*r)
def safe (r x : Nat) := Twelve.allowed (bits r) x
def go (r x : Nat) := feed (bits r) x
def state (t x : Nat) := build (ground t) x

theorem size (r : Nat) : (bits r).length=9*r := by
  have a (t n : Nat) : (window t n).length=n := by
    induction n generalizing t with
    | zero => rfl
    | succ n ih => rw [window,List.length_cons,ih]
  exact a _ _

theorem time (r s : Nat) : bits (r+s)=bits r++bits s := by
  have a (t u v : Nat) : window t (u+v)=window t u++window (t+u) v := by
    induction u generalizing t with
    | zero => rw [Nat.zero_add,window,List.nil_append,Nat.add_zero]
    | succ u ih => rw [Nat.succ_add,window,ih,window,List.cons_append,show t+1+u=t+u.succ by omega]
  have b (t n : Nat) : window (9*r+t) n=window t n := by
    induction n generalizing t with
    | zero => rfl
    | succ n ih => rw [window,Nat.add_assoc,ih,window,clock,clock,show (9*r+t)%9=t%9 by omega]
  rw [bits,Nat.mul_add,a,Nat.zero_add,show window (9*r) (9*s)=window 0 (9*s) from b 0 _]
  rfl

theorem together (r s x : Nat) :
    safe (r+s) x=(safe r x && safe s (go r x)) ∧ go (r+s) x=go s (go r x) := by
  simp only [safe,go,time,Twelve.append,Store.append,and_self]

theorem part {t n x : Nat} (h : Twelve.allowed (window t n) x=true) :
    Gap (state t x) n (state (t+n) (feed (window t n) x)) := by
  induction n generalizing t x with
  | zero => exact Gap.refl _
  | succ n ih =>
    rw [window,Twelve.allowed,Bool.and_eq_true] at h
    have k : clock t=false → x.testBit 0=false := by
      intro e
      simpa only [e,Bool.false_or,Bool.not_eq_true'] using h.1
    have z := Gap.single (ground (t+1)) _ _ k
    rw [restore] at z
    rw [window,feed,show t+n.succ=t+1+n by omega,Nat.add_comm n 1]
    exact z.trans (ih h.2)

theorem follow {r x : Nat} (h : safe r x=true) :
    Gap (state 0 x) (9*r) (state 0 (go r x)) := by
  have z := part (t:=0) (n:=9*r) h
  have p : ground (0+9*r)=ground 0 := by
    funext i
    rw [ground,ground,field,field,show (0+9*r)%9=0%9 by omega]
  rw [state,state,p] at z
  exact z

end Rule30.Watched.Control.Fifteen
