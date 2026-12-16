import Rule30.DoubleRelayBobbinUniversal

/-! Preprocessing self-input inside a finite two-counter machine.
On 2^p this program computes 7^p * 11^(2^p). This is the fixed
interpreter's input for table number p, label 0 and counters 2^p,0. -/
namespace Rule30.DoubleRelay.Bobbin.Diagonal
open Two Two.Quotient
open Universal (pack P X I T testI testX testT)
set_option Elab.async false

inductive Phase where
  | seed | pop | twice | put | done
  deriving DecidableEq, Repr

def alphabet : Alphabet Phase where
  list := [.seed,.pop,.twice,.put,.done]
  all q := by cases q <;> decide

def prep : Quotient.Program Phase
  | .seed => some ⟨0,10,.pop,.done⟩
  | .pop => some ⟨1,6,.twice,.done⟩
  | .twice => some ⟨10,24,.twice,.put⟩
  | .put => some ⟨4,10,.put,.pop⟩
  | .done => none

def Reach (a b : State Phase) := ∃ k,iterateSource (Quotient.next prep) a k=b

theorem Reach.trans {a b c} (g : Reach a b) (h : Reach b c) : Reach a c := by
  obtain ⟨i,u⟩ := g
  obtain ⟨j,v⟩ := h
  exact ⟨i+j,by rw [compose,u,v]⟩

private theorem yes {q r : Phase} {x y : Nat} (d a : Nat) (z : Phase) (n : Nat)
    (e : prep q = some ⟨d,a,r,z⟩)
    (l : x=(d+1)*n) (h : y=(a+1)*n) : Reach (q,x) (r,y) := by
  refine ⟨1,?_⟩
  subst x y
  simp [iterateSource, Quotient.next, e, Order.eval, Order.accept, Nat.mul_div_cancel_left]

private theorem no {q z : Phase} {x : Nat} (d a : Nat) (r : Phase)
    (e : prep q = some ⟨d,a,r,z⟩) (h : x%(d+1) ≠ 0) : Reach (q,x) (z,x) := by
  refine ⟨1,?_⟩
  simp [iterateSource, Quotient.next, e, Order.eval, Order.accept, h]

theorem twice (p x i t : Nat) :
    Reach (.twice,pack p x 0 i 0 t) (.put,pack p 0 0 i 0 (t+2*x)) := by
  induction x generalizing t with
  | zero => exact no 10 24 .twice rfl (by simp [testX])
  | succ x ih =>
    have g : Reach (.twice,pack p (x+1) 0 i 0 t) (.twice,pack p x 0 i 0 (t+2)) := by
      apply yes 10 24 .put (pack p x 0 i 0 t) rfl (X _ _ _ _ _ _)
      rw [T,T]
      omega
    have u := g.trans (ih (t+2))
    rwa [show t+2+2*x=t+2*(x+1) by omega] at u

theorem put (p x i t : Nat) :
    Reach (.put,pack p x 0 i 0 t) (.pop,pack p (x+t) 0 i 0 0) := by
  induction t generalizing x with
  | zero => exact no 4 10 .put rfl (by simp [testT])
  | succ t ih =>
    have g : Reach (.put,pack p x 0 i 0 (t+1)) (.put,pack p (x+1) 0 i 0 t) :=
      yes 4 10 .pop (pack p x 0 i 0 t) rfl (T _ _ _ _ _ _) (X _ _ _ _ _ _)
    have u := g.trans (ih (x+1))
    rwa [show x+1+t=x+(t+1) by omega] at u

theorem pop (p x i : Nat) :
    Reach (.pop,pack p x 0 i 0 0) (.done,pack (p+i) (2^i*x) 0 0 0 0) := by
  induction i generalizing p x with
  | zero =>
    rw [Nat.pow_zero,Nat.one_mul,Nat.add_zero]
    exact no 1 6 .twice rfl (by simp [testI])
  | succ i ih =>
    have g : Reach (.pop,pack p x 0 (i+1) 0 0) (.twice,pack (p+1) x 0 i 0 0) :=
      yes 1 6 .done (pack p x 0 i 0 0) rfl (I _ _ _ _ _ _) (P _ _ _ _ _ _)
    have u := g.trans (twice (p+1) x i 0)
    rw [Nat.zero_add] at u
    have v := u.trans (put (p+1) 0 i (2*x))
    rw [Nat.zero_add] at v
    rw [show p+(i+1)=p+1+i by omega,Nat.pow_succ,Nat.mul_assoc]
    exact v.trans (ih (p+1) (2*x))

theorem power (p : Nat) : Reach (.seed,2^p) (.done,pack p (2^p) 0 0 0 0) := by
  have g : Reach (.seed,2^p) (.pop,pack 0 1 0 p 0 0) :=
    yes 0 10 .done (2^p) rfl (Nat.one_mul _).symm (by simp [pack])
  have u := g.trans (pop 0 1 p)
  rwa [Nat.zero_add,Nat.mul_one] at u

def width := (layout alphabet prep).length+1
def pre : Fin width → Instr (Fin width) := table alphabet prep

def seed (p : Nat) : Config (Fin width) := Quotient.initial alphabet prep (.seed,2^p)

theorem prepared (p : Nat) :
    ∃ k, let t := iterateSource (Two.step pre) (seed p) k
         stopped pre t ∧ t.x=pack p (2^p) 0 0 0 0 ∧ t.y=0 := by
  obtain ⟨k,e⟩ := power p
  refine ⟨clock prep (.seed,2^p) k,?_⟩
  have h := boundary alphabet prep (.seed,2^p) k
  rw [e] at h
  exact ⟨h.2.2.mpr rfl,h.1,h.2.1⟩

end Rule30.DoubleRelay.Bobbin.Diagonal
