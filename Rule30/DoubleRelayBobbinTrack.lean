import Rule30.DoubleRelayBobbinWeaveCompiler

/-! The power-of-two track selector. The even-index sweeps
continue until the first odd-length tape. The following sweep
selects the odd positions and writes the prescribed substitution. -/
namespace Rule30.DoubleRelay.Bobbin.Track
open HiddenTile.Ivy.Fifo (Word)
open Weave (Machine State)
set_option Elab.async false

def thin : Word → Word
  | [] => []
  | [a] => [a]
  | a::_::w => a::thin w

theorem thin_length (w : Word) : (thin w).length=(w.length+1)/2 := by
  induction w using thin.induct with
  | case1 => rfl
  | case2 a => simp [thin]
  | case3 a b w ih => rw [thin,List.length_cons,ih,List.length_cons,List.length_cons];omega

theorem thin_at (w : Word) (i : Nat) : (thin w)[i]?=w[2*i]? := by
  induction w using thin.induct generalizing i with
  | case1 => simp [thin]
  | case2 a =>
    cases i
    · rfl
    rw [thin,List.getElem?_eq_none (by simp),List.getElem?_eq_none (by simp;omega)]
  | case3 a b w ih =>
    cases i with
    | zero => rfl
    | succ i =>
      rw [thin,List.getElem?_cons_succ,Nat.mul_succ,List.getElem?_cons_succ,
        List.getElem?_cons_succ,ih]

theorem thin_tail (w : Word) (i : Nat) : (thin w.tail)[i]?=w[2*i+1]? := by
  rw [thin_at]
  cases w <;> simp

def emit (P : Word) (b : Bool) := if b then P else [false]

def machine (P : Word) : Machine where
  delta _ _ := true
  out p q a := if q then [] else if p then emit P a else [a]

theorem halve (P w : Word) :
    (machine P).turn (false,w)=(decide (w.length%2=1),thin w) := by
  induction w using thin.induct with
  | case1 => rfl
  | case2 a => rfl
  | case3 a b w ih =>
    have e : (machine P).turn (false,a::b::w)=
        let s := (machine P).turn (false,w)
        (s.1,a::s.2) := rfl
    rw [e,ih,thin,List.length_cons,List.length_cons,show (w.length+1+1)%2=w.length%2 by omega]

theorem substitute (P w : Word) :
    (machine P).turn (true,w)=(decide (w.length%2=0),(thin w.tail).flatMap (emit P)) := by
  induction w using thin.induct with
  | case1 => rfl
  | case2 a => rfl
  | case3 a b w ih =>
    have e : (machine P).turn (true,a::b::w)=
        let s := (machine P).turn (true,w)
        (s.1,emit P b++s.2) := rfl
    have q : thin (a::b::w).tail=b::thin w.tail := by cases w <;> rfl
    rw [e,ih,q,List.flatMap_cons,List.length_cons,List.length_cons,
      show (w.length+1+1)%2=w.length%2 by omega]

theorem down (P w : Word) (h n : Nat) (l : w.length=2^h*n) :
    ∃u : Word,(machine P).state (false,w) h=(false,u) ∧ u.length=n ∧
      ∀i : Nat,u[i]?=w[2^h*i]? := by
  induction h generalizing n with
  | zero =>
    rw [Nat.pow_zero,Nat.one_mul] at l
    exact ⟨w,rfl,l,fun i => by simp⟩
  | succ h ih =>
    rw [Nat.pow_succ,Nat.mul_assoc] at l
    obtain ⟨u,r,d,e⟩ := ih _ l
    refine ⟨thin u,?_,?_,?_⟩
    · rw [Machine.state,r,halve,d,show (2*n)%2=0 by omega];rfl
    · rw [thin_length,d];omega
    intro i
    rw [thin_at,e,Nat.pow_succ,Nat.mul_assoc]

theorem half_selection (P w : Word) (h t : Nat) (l : w.length=2^h*(4*t+1)) :
    ∃u : Word,(machine P).state (false,w) (h+1)=(true,u) ∧ u.length=2*t+1 ∧
      ∀i : Nat,u[i]?=w[2^h*(2*i)]? := by
  obtain ⟨v,d,e,f⟩ := down P w h (4*t+1) l
  refine ⟨thin v,?_,?_,?_⟩
  · rw [Machine.state,d,halve,e,show (4*t+1)%2=1 by omega];rfl
  · rw [thin_length,e];omega
  intro i
  rw [thin_at,f]

theorem residue (P w : Word) (h t : Nat) (l : w.length=2^h*(4*t+1)) :
    ∃u : Word,(machine P).state (false,w) (h+2)=(false,u.flatMap (emit P)) ∧ u.length=t ∧
      ∀i : Nat,u[i]?=w[2^h*(4*i+2)]? := by
  obtain ⟨v,d,e,f⟩ := half_selection P w h t l
  refine ⟨thin v.tail,?_,?_,?_⟩
  · rw [Machine.state,d,substitute,e,show (2*t+1)%2=1 by omega];rfl
  · rw [thin_length,List.length_tail,e];omega
  intro i
  rw [thin_tail,f,show 2*(2*i+1)=4*i+2 by omega]

theorem quarters (h : Nat) :
    2^(h+2)=2^h*4 ∧ 2^(h+2)/4=2^h ∧ 2^(h+2)/2=2^h*2 := by
  rw [Nat.pow_add,show (2:Nat)^2=4 by decide]
  omega

theorem schedule (P w : Word) (M h t : Nat) (m : M=2^(h+2)) (l : w.length=M*t+M/4) :
    ∃u : Word,(machine P).state (false,w) (h+2)=(false,u.flatMap (emit P)) ∧ u.length=t ∧
      ∀i : Nat,u[i]?=w[M*i+M/2]? := by
  have d (i : Nat) : M*i=2^h*(4*i) := by rw [m,(quarters h).1,Nat.mul_assoc]
  rw [d,m,(quarters h).2.1,←Nat.mul_succ] at l
  obtain ⟨u,a,b,c⟩ := residue P w h t l
  refine ⟨u,a,b,fun i => ?_⟩
  rw [c,d,m,(quarters h).2.2,Nat.mul_add]

theorem progression (P w : Word) (M h t : Nat) (m : M=2^(h+2)) (l : w.length=M*t+M/4)
    (u : Word) (size : u.length=t) (a : ∀i,i<t → w[M*i+M/2]?=u[i]?) :
    (machine P).state (false,w) (h+2)=(false,u.flatMap (emit P)) := by
  obtain ⟨v,d,e,f⟩ := schedule P w M h t m l
  have z : v=u := by
    apply List.ext_getElem?
    intro i
    by_cases b : i<t
    · rw [f,a _ b]
    rw [List.getElem?_eq_none (by omega),List.getElem?_eq_none (by omega)]
  rwa [z] at d

theorem empty_later (m : Machine) (s : State) (h : s.2=[]) (k : Nat) :
    (m.state s k).2=[] := by
  induction k with
  | zero => exact h
  | succ k ih => rw [Machine.state,Machine.turn,ih];rfl

theorem shifted (m : Machine) (s : State) (k : Nat) :
    Weave.Stops m.compile s ↔ Weave.Stops m.compile (m.state s k) := by
  rw [Machine.terminal,Machine.terminal]
  constructor
  · rintro ⟨j,h⟩
    exact ⟨j,by rw [←Machine.advance,Nat.add_comm,Machine.advance];exact empty_later _ _ h _⟩
  rintro ⟨j,h⟩
  exact ⟨k+j,by rw [Machine.advance];exact h⟩

theorem prior (m : Machine) (s : State) (k : Nat) (e : (m.state s k).2≠[])
    (j : Nat) (l : j≤k) : (m.state s j).2≠[] := by
  intro h
  apply e
  rw [←Nat.add_sub_of_le l,Machine.advance]
  exact empty_later _ _ h _

theorem terminal (P w : Word) (M h t : Nat) (m : M=2^(h+2)) (l : w.length=M*t+M/4)
    (u : Word) (size : u.length=t) (a : ∀i,i<t → w[M*i+M/2]?=u[i]?) :
    Weave.Stops (machine P).compile (false,w) ↔
      Weave.Stops (machine P).compile (false,u.flatMap (emit P)) := by
  rw [shifted (machine P) (false,w) (h+2),progression P w M h t m l u size a]

end Rule30.DoubleRelay.Bobbin.Track
