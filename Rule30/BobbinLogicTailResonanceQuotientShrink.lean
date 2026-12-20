import Rule30.BobbinLogicReturnRebaseOffset

/-! A negative offset lets an arm consume some of its own population
to restore the controller. Zero fixes the whole missing suffix.
Testing one more block determines the multiplier, and testing two
blocks then removes false positives. Each test has its own duration. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Resonance.Quotient.Shrink
open Action (rep)
open Rebase.Offset (latent strips exit)
set_option Elab.async false

def Moves (p : Digit) (c a : Tape) (r d m budget : Nat) :=
  ∀n, ∃t, 0<t ∧ t≤budget ∧
    turns (Rebase.Offset.row p c a (r+5*n)) t=Rebase.Offset.row p c a (d+m*n)

variable {p : Digit} {c a : Tape} {r d m budget : Nat}

/-- Absorb the common number of units into the head. The initial
normalized size at n=0 stays the same. -/
theorem recut (h : Moves p c a r d m budget) (e : d≤r) :
    Moves p (c++rep a d) a (r-d) 0 m budget := by
  intro n
  obtain ⟨t,f,g,u⟩ := h n
  refine ⟨t,f,g,?_⟩
  unfold Rebase.Offset.row at u ⊢
  rw [List.append_assoc,List.append_assoc,←rep.add,←rep.add,
      show d+(r-d+5*n)=r+5*n by omega,Nat.zero_add]
  exact u

structure Test (q : Digit) (v : Tape) (s : Digit) (w : Tape)
    (k m budget : Nat) : Prop where
  productive : 0<w.length
  removed : 0<k
  multiplier : 0<m
  zero : ∃t,0<t ∧ t≤budget ∧ turns (latent q v s w k) t=⟨q,v⟩
  one : ∃t,0<t ∧ t≤budget ∧ turns (latent q v s w (k+5)) t=latent q v s w m
  two : ∃t,0<t ∧ t≤budget ∧ turns (latent q v s w (k+10)) t=latent q v s w (m*2)

theorem needed (h : Moves p c a r 0 m budget) (pos : 0<r) (mul : 0<m)
    (active : 0<(send 0 a).ones.length) :
    Test (send p c).write (send p c).ones (send 0 a).write
      (send (send p c).write a).ones r m budget := by
  refine ⟨?_,pos,mul,?_,?_,?_⟩
  · rw [Suffix.extent];exact active
  · have z := h 0
    simp only [Nat.mul_zero,Nat.add_zero,Rebase.Offset.profile] at z
    simpa only [latent,exit,strips,List.append_nil] using z
  · simpa only [Nat.mul_one,Nat.zero_add,Rebase.Offset.profile] using h 1
  · simpa only [Nat.zero_add,Rebase.Offset.profile] using h 2

variable {q s : Digit} {v w : Tape} {k : Nat}

theorem extract (h : Test q v s w k m budget) :
    ∃t,0<t ∧ t≤budget ∧
      let x := latent q v s w k
      let z := turns x t
      z.write=q ∧ z.ones=v ∧ x.ones.take z.ones.length=z.ones ∧
      x.ones.length-z.ones.length=k*w.length ∧ z.ones.length<x.ones.length ∧
      (x.ones.drop z.ones.length).take w.length=w := by
  obtain ⟨t,f,g,u⟩ := h.zero
  refine ⟨t,f,g,?_⟩
  dsimp only
  rw [u,latent,List.take_left,List.drop_left,List.length_append,
      Rebase.Offset.mass,Nat.add_sub_cancel_left,Rebase.Offset.head s w k h.removed]
  have a := Nat.mul_pos h.removed h.productive
  simp [a]

theorem next (h : Test q v s w k m budget) :
    ∃t,0<t ∧ t≤budget ∧
      let z := turns (latent q v s w (k+5)) t
      z.ones.take v.length=v ∧ z.ones.drop v.length=strips s w m ∧
      z.ones.length-v.length=m*w.length ∧ v.length<z.ones.length := by
  obtain ⟨t,f,g,u⟩ := h.one
  refine ⟨t,f,g,?_⟩
  dsimp only
  rw [u,latent,List.take_left,List.drop_left,List.length_append,
    Rebase.Offset.mass,Nat.add_sub_cancel_left]
  have a := Nat.mul_pos h.multiplier h.productive
  simp [a]

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Resonance.Quotient.Shrink
