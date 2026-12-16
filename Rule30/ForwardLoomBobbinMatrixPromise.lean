import Rule30.ForwardLoomBobbinMatrixNearest

namespace Rule30.ForwardLoom.Bobbin.Matrix
open Rule30.HiddenTile.Ivy.Fifo (Word line)
open Rotor.Front.Pair.Compass.Queue
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Packet (Has)

open Stripe (input rings quiet Only Avoid)
variable {w v : Word}

theorem only (a : Only w) : rings (board w) := by
  obtain ⟨j,h⟩ := firstGroup w
  apply (found h).answer.mpr
  by_cases z : j=sentinel w
  · rw [loadedAt,if_pos z];decide
  have e : ∀m : Mask,(∀r : Fin 5, mark m r.val=true → r.val=3) → gate m=true :=
    by decide +kernel
  rw [loadedAt,if_neg z]
  apply e
  intro r b
  rw [get] at b
  have := a _ b
  omega

theorem avoid (a : Avoid w) (b : ∃i,input w i=true) : quiet (board w) := by
  obtain ⟨j,h⟩ := firstGroup w
  apply (found h).silent
  have c : j≠sentinel w := by
    rintro rfl'
    obtain ⟨i,p⟩ := b
    have d := Stripe.inputBound p
    have u : i/5<sentinel w := by unfold sentinel;omega
    have z := h.2.1 (i/5) (by omega)
    rw [loadedAt,if_neg (Nat.ne_of_lt u)] at z
    have e := get w (i/5) ⟨i%5,by omega⟩
    dsimp only at e
    rw [z,show 5*(i/5)+i%5=i by omega,p] at e
    simp [mark] at e
  have g := h.2.2
  intro z
  rw [gate,beq_eq_false_iff_ne.mpr g,Bool.false_or,Bool.and_eq_true] at z
  have t := z.1
  rw [loadedAt,if_neg c,show mark (group w j) 3=_ from get w j 3] at t
  exact a _ t (by change (5*j+3)%5=3;omega)

theorem preserves (a : Stripe.Domain w) : rings (board w) ↔ Port.drains w := by
  by_cases b : Only w
  · exact iff_of_true (only b) b.drains
  obtain ⟨h,g⟩ := a.resolve_left b
  have e : ∃i,input w i=true := Classical.byContradiction (fun z => b fun i l => (z ⟨i,l⟩).elim)
  exact iff_of_false (fun ⟨t,r⟩ => avoid g e t r) (g.live h e)

theorem allZeros (a : padding v) (j : Nat) : Only (form j 0 v) := by
  obtain ⟨_,r,z⟩ := a
  intro i p
  have c := (Stripe.scanBits _ (Fifo.phase i)).mpr ⟨i,p,rfl⟩
  rw [form,List.append_assoc,blank,Fifo.scan.append,
    show Fifo.scan 0 (bits 0)=⟨0,[]⟩ by decide] at c
  change Fifo.phase i∈(Fifo.scan 0 v).ones at c
  rw [z,List.mem_replicate] at c
  exact congrArg Fin.val c.2

theorem result (a : padding v) (j : Nat) (m : Mask) :
    rings (board (form j m v)) ↔ gate m=true := by
  by_cases z : m=0
  · subst m
    exact iff_of_true (only (allZeros a j)) (by decide)
  exact (atHead j m v z).answer

def Domain (w : Word) := Stripe.Domain w ∨ ∃j m v,padding v ∧ w=form j m v

theorem exactAlarm (a : Domain w) : rings (board w) ↔ Port.drains w := by
  rcases a with h|⟨j,m,v,b,rfl⟩
  · exact preserves h
  exact (result b j m).trans (fates b j m).symm

end Rule30.ForwardLoom.Bobbin.Matrix
