import Rule30.CouplerStripeHaloLoad

/-! A bounded projection of a growing physical register. Every six
decrements the projection returns. The two new positions of the OR
are certified at fixed common times, independent of both inputs. -/
namespace Rule30.WriteChain.Halo
open Strip
open Rule30.Coupler
set_option Elab.async false
set_option maxRecDepth 8192

set_option maxHeartbeats 3500000

open Launch

def blocks (k : Nat) := 2*k+5
def turns (k : Nat) := 3*blocks k+1
def slot (k : Nat) := 7+turns k
def clock (k : Nat) := 4+2*turns k+14
def shift (s : Bool) := 2+(!s).toNat
def shape (j : Nat) (c d : Bool) := pad j [false,false,c,d]
def data (b q : Bool) (v : Word) := receiver b (guard q v)
def store (k : Nat) (b q : Bool) (v : Word) := body b (data b q v) (turns k)
def core (b q : Bool) := (body b (data b q []) 16).take 20

private theorem first (b q : Bool) (v : Word) :
    (data b q v).take 20=(data b q []).take 20 := by
  have g {n : Nat} {v w : Word} {u : Bool} (h : v.take (n+1)=w.take (n+1)) :
      (raw u v).take n=(raw u w).take n := by
    rw [←raw_take,h,raw_take]
  rw [data,data,receiver,receiver,List.take_drop,List.take_drop]
  apply congrArg (List.drop 10)
  unfold east4 east3 east2 east1
  apply g
  apply g
  apply g
  apply g
  rfl

private theorem closed : ∀b q : Bool, (body b (core b q) 6).take 20=core b q :=
  by decide +kernel

theorem kept (k : Nat) (b q : Bool) (v : Word) :
    (store k b q v).take 20=core b q := by
  induction k with
  | zero => exact body_take b 16 (first b q v)
  | succ k ih =>
    unfold store at ih ⊢
    rw [show turns (k+1)=turns k+6 by unfold turns blocks;omega,body_add]
    have l := congrArg (List.take 20) ih
    simp only [List.take_take,Nat.min_self] at l
    exact (body_take b 6 l).trans (closed b q)

def seen (w : Word) (t i : Nat) (c d : Bool) :=
  (forward w t).take (shape i c d).length=shape i c d

private theorem firstRead : ∀b q : Bool,
    (forward (stock 0 b (core b q)) 14).take (shape 2 false (b || q)).length=
      shape 2 false (b || q) := by decide +kernel

private theorem secondRead : ∀b q : Bool,
    (forward (stock 0 b (core b q)) 16).take (shape (shift (b || q)) (b || q) false).length=
      shape (shift (b || q)) (b || q) false := by decide +kernel

theorem readings (k : Nat) (b q : Bool) (v : Word) :
    let w := stock 0 b (store k b q v)
    seen w 14 2 false (b || q) ∧ seen w 16 (shift (b || q)) (b || q) false := by
  have h : (stock 0 b (store k b q v)).take 26=stock 0 b (core b q) := by
    change false::false::true::true::false::b::(store k b q v).take 20=_
    rw [kept]
    rfl
  have p {t i : Nat} {c d : Bool} (l : (shape i c d).length+t≤26)
      (e : (forward (stock 0 b (core b q)) t).take (shape i c d).length=shape i c d) :
      seen (stock 0 b (store k b q v)) t i c d := by
    rw [seen,←forward_take,←Nat.min_eq_left l,←List.take_take,h,forward_take]
    exact e
  exact ⟨p (by cases b <;> cases q <;> decide) (firstRead b q),
    p (by cases b <;> cases q <;> decide) (secondRead b q)⟩

theorem seen.found {w : Word} {t i : Nat} {c d : Bool} (h : normal w)
    (e : seen w t i c d) : place w t=i ∧ Pair (evolve w t) c d := by
  have g := List.take_append_drop (shape i c d).length (forward w t)
  rw [show (forward w t).take (shape i c d).length=shape i c d from e] at g
  generalize (forward w t).drop (shape i c d).length=z at g
  rw [shape,padAppend,extension] at g
  have a := congrArg trim g
  have l : trim (evolve w t)=evolve w t := h.always t
  rw [unpad,unpad,l] at a
  have r : evolve w t=false::false::c::d::z := a.symm
  have s := congrArg List.length g
  rw [padSize,padSize,r] at s
  simp only [List.cons_append,List.nil_append] at s
  exact ⟨by omega,by rw [r];exact ⟨⟨rfl,rfl⟩,rfl,rfl⟩⟩

end Rule30.WriteChain.Halo
