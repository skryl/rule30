import Rule30.TwoRenewSign

/-!
A physical high place in Y can choose the complete signed update of
X. Neither the pending X operand nor any following material changes.
-/
namespace Rule30.Two.Renewal.Sign.Chain
open Routing.Op (LeftEq)

structure Pair where
  x : Nat
  y : Nat
  k : Nat
  l : Nat
  first : y/2<4^k
  second : x/2<4^l

def places (n : Nat) := (Compare.width (n/2)+1)/2

theorem fits (n : Nat) : n/2<4^places n := by
  rw [show 4=2^2 by decide,←Nat.pow_mul]
  exact Nat.lt_of_lt_of_le (Compare.fits (n/2))
    (Nat.pow_le_pow_right (by decide) (by unfold places;omega))

def Pair.direct (x y : Nat) : Pair :=
  ⟨x,y,places y,places x,fits y,fits x⟩

def source (q : Query) (a : Pair) (z : Row) := q.initial a.y a.k (tape a.x a.l z)
def call (q : Query) (a : Pair) (z : Row) := q.exit (source q a z) a.k
def high (q : Query) (a : Pair) (z : Row) := q.bankRow (source q a z)
def reroute (q : Query) (a : Pair) (z : Row) (i : Nat) :=
  start (changedNext (start (high q a z) i)) (a.k-i-1)

def firstZero (q : Query) (a : Pair) := decide (q.amount a.y=0)
def exposed (a : Pair) (i : Nat) := decide (a.y/2/4^i<2)
def final (a : Pair) (x : Row) := start (main x) a.l

theorem issued (q : Query) (a : Pair) (z : Row) :
    Ready (call q a z) a.x a.l z ∧ call q a z 0=firstZero q a := by
  obtain ⟨_,_,_,b,g,h⟩ := q.law a.y a.k (tape a.x a.l z) a.first
  exact ⟨⟨h,g⟩,b⟩

theorem revised (q : Query) (a : Pair) (z : Row) {i : Nat} (l : i<a.k) :
    Ready (reroute q a z i) a.x a.l z ∧
      reroute q a z i 0=(firstZero q a ^^ exposed a i) := by
  let m := a.k-i-1
  have e : i+(m+1)=a.k := by unfold m;omega
  have h := (q.issued a.y a.k (tape a.x a.l z)).1.head.2.2.2
  have t : Feedback.Five.OutPort.Armed (high q a z)
      (bank (a.y/2) (i+(m+1))) (tape a.x a.l z) := by rw [e];exact h
  obtain ⟨u,g,b⟩ := switch t (by rw [e];exact a.first)
  rw [e] at b
  have w : start (high q a z) a.k 0=firstZero q a := (issued q a z).2
  rw [w] at b
  have r : ∀ c d f : Bool, (c≠d ↔ f=true) → c=(d ^^ f) := by decide
  exact ⟨⟨u,g⟩,r _ _ _ (by rw [exposed,decide_eq_true_eq];exact b)⟩

theorem output (a : Pair) (x z : Row) (h : Ready x a.x a.l z) :
    rawInput x a.l=a.x ∧ value x a.l=result a.x (x 0) ∧
    final a x 0=decide (value x a.l=0) ∧ final a x 1=true ∧ LeftEq (final a x) z := by
  obtain ⟨r,v,_,b⟩ := h.read a.second
  obtain ⟨u,_,g⟩ := h.release a.second
  exact ⟨r,v,b,g,u⟩

theorem changes (q : Query) (a : Pair) (z : Row) {i : Nat} (l : i<a.k) :
    let u := call q a z
    let v := reroute q a z i
    rawInput u a.l=a.x ∧ rawInput v a.l=a.x ∧
    (value v a.l≠value u a.l ↔ a.y/2/4^i<2) ∧
    (final a v 0≠final a u 0 ↔ a.y/2/4^i<2 ∧ a.x≤1) ∧
    LeftEq (final a u) z ∧ LeftEq (final a v) z := by
  obtain ⟨b,e⟩ := issued q a z
  obtain ⟨c,f⟩ := revised q a z l
  obtain ⟨r,p,w,_,g⟩ := output _ _ _ b
  obtain ⟨s,t,h,_,d⟩ := output _ _ _ c
  dsimp only
  refine ⟨r,s,?_,?_,g,d⟩
  · rw [t,p,e,f,exposed,result,result]
    by_cases m : a.y/2/4^i<2 <;> cases firstZero q a <;> simp [m] <;> omega
  rw [h,w,t,p,e,f,exposed,result,result]
  by_cases m : a.y/2/4^i<2 <;> cases firstZero q a <;> simp [m] <;> omega

end Rule30.Two.Renewal.Sign.Chain
