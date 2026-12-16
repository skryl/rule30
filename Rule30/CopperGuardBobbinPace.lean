import Rule30.CopperGuardBobbinMask

/-!
One common setting for all numeric increments in an interval.
The first m+1 groups of five X records are left untouched by
the data. The bare clock, phase and period require no payload.
-/
namespace Rule30.Copper.GuardBobbin
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word line tick takeOne)
open ForwardLoom.Bobbin (source X Y Logic.bit)
open ForwardLoom.Bobbin.Fifo
open Queue.Flare.Focus.Path (state live)
open Queue.Binary (age body)

open Queue.Fast (Clock)

def n (m h : Nat) := 5*(h+6*m+3)+3
def rank (m h : Nat) := K (n m h)
def clock (k : Nat) := (GuardFork.Socket.mk source k 0 0).clock
def cycle (k : Nat) := 2^(k+1)*2

structure Trial where
  a : Nat
  p : Nat
  t : Nat

def leading (m : Nat) (v : Trial) := m+1+v.a
def paint (m h : Nat) (v : Trial) (i : Nat) :=
  raw (clock (rank m h)) (rank m h) (v.p*(v.t+Q^leading m v*i))

def valid (m h : Nat) (v : Trial) :=
  v.a<h ∧ v.p%4=1 ∧ v.t<cycle (rank m h) ∧ paint m h v 0=true ∧
    ∀ i, 0<i → i≤limit m → paint m h v i=false

theorem scale (c : Clock) (k p u t z : Nat) (b : p*t=u+cycle k*z) (y : Nat) :
    raw c k (p*(t%cycle k+y))=raw c k (u+p*y) := by
  have h : p*(t%cycle k)%cycle k=u%cycle k := by
    rw [Nat.mul_mod_mod,b,Nat.add_mul_mod_self_left]
  unfold cycle at h ⊢
  rw [Nat.mul_add,Nat.add_comm,Nat.add_comm u,←periodic,←periodic c k (p*y) u,h]

theorem possible (m : Nat) : ∃ h v, v.p<Q^h ∧ valid m h v := by
  obtain ⟨h,l⟩ := isolate (limit m)
  let k := rank m h
  let r := k+1-25*(m+1)
  have f : 25*(m+1)+r=k+1 := by unfold r k rank K n;omega
  have bound : Q^h≤2^r := by
    rw [Q,←Nat.pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by unfold r k rank K n;omega)
  obtain ⟨s,d,g,j,x,y⟩ := l (clock k) k (m+1) r f bound
  have w := j.less (by decide)
  obtain ⟨u,len,eq⟩ := j
  obtain ⟨a,p,e,o,b⟩ := split u (eq.symm ▸ g)
  rw [len] at e
  rw [eq] at b
  have small : p<Q^h := Nat.lt_of_le_of_lt
    (Nat.le_mul_of_pos_left p (Nat.pow_pos (by decide : 0<Q))) (b ▸ w)
  obtain ⟨t,z,inv⟩ := inverse p (k+1+1) (Q^(m+1)*s) o
  rw [Nat.pow_succ 2 (k+1)] at inv
  let v : Trial := ⟨a,p,t%cycle k⟩
  have correct (i : Nat) : paint m h v i=grid (clock k) k (m+1) (s+i*d) := by
    change raw (clock k) k (p*(t%cycle k+Q^(m+1+a)*i))=_
    rw [scale _ _ _ _ _ _ inv,grid,Nat.mul_add,b,Nat.pow_add _ (m+1) a]
    exact congrArg (raw (clock k) k) (congrArg (Nat.add (Q^(m+1)*s)) (by ac_rfl))
  refine ⟨h,v,small,e,o,Nat.mod_lt _ (Nat.mul_pos (Nat.two_pow_pos _) (by decide)),?_,?_⟩
  · rw [correct,Nat.zero_mul,Nat.add_zero];exact x
  exact fun i a b => (correct i).trans (y i a b)

end Rule30.Copper.GuardBobbin
