import Rule30.ForwardLoomBobbinMatrixLayout

namespace Rule30.ForwardLoom.Bobbin.Matrix
open Rule30.HiddenTile.Ivy.Fifo (Word line)
open Rotor.Front.Pair.Compass.Queue
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Packet (Has)

open Stripe (rings quiet)

def FirstGroup (w : Word) (j : Nat) :=
  j≤sentinel w ∧ (∀i,i<j → loadedAt w i=0) ∧ loadedAt w j≠0

theorem firstGroup (w : Word) : ∃j,FirstGroup w j := by
  have find (j : Nat) (l : j≤sentinel w) :
      (∀i,i<j → loadedAt w i=0) ∨ ∃k,FirstGroup w k := by
    induction j with
    | zero => exact .inl (by intro;omega)
    | succ j ih =>
      rcases ih (by omega) with h|h
      · by_cases b : loadedAt w j=0
        · left
          intro i z
          rcases Nat.eq_or_lt_of_le (by omega : i≤j) with rfl|v
          · exact b
          exact h _ v
        exact .inr ⟨j,by omega,h,b⟩
      exact .inr h
  rcases find _ (Nat.le_refl _) with h|h
  · exact ⟨sentinel w,Nat.le_refl _,h,by rw [loadedAt,if_pos rfl];decide⟩
  exact h

theorem found {w : Word} {j : Nat} (h : FirstGroup w j) :
    Event (board w) j (loadedAt w j) := by
  obtain ⟨a,b,c⟩ := h
  refine ⟨c,?_⟩
  intro i l
  have g : entry i≤j := by unfold post at l;unfold entry;omega
  rw [board,if_pos (by unfold sentinel at a;unfold post at l;unfold roof post;omega),layer]
  rcases Nat.eq_or_lt_of_le g with e|e
  · rw [e]
  have d : (i-post j).toNat<528 := by
    unfold entry at e
    unfold post
    omega
  rw [patch,b _ e,show scatter 0=0 by decide,Nat.zero_testBit,patch,missing _ _ (.inl d)]

theorem physical (w : Word) : rings (board w) ↔
    ∃j,FirstGroup w j ∧ gate (loadedAt w j)=true := by
  constructor
  · intro r
    obtain ⟨j,h⟩ := firstGroup w
    exact ⟨j,h,(found h).answer.mp r⟩
  rintro ⟨j,h,e⟩
  exact (found h).answer.mpr e

theorem placed (j : Nat) (m : Mask) (v : Word) : loadedAt (form j m v) j=m := by
  have l : (form j m v).length=5*j+5+v.length := by simp [form,bits];omega
  rw [loadedAt,if_neg (by unfold sentinel;omega)]
  apply distinct _ _
  intro r
  have h := r.isLt
  rw [get,Stripe.input,form,List.getElem?_append_left (by simp [bits] <;> omega),
    List.getElem?_append_right (by simp),List.length_replicate,Nat.add_sub_cancel_left,
    bits,List.getElem?_eq_getElem (by simp),List.getElem_ofFn]
  rfl

theorem prior (j : Nat) (m : Mask) (v : Word) (i : Nat) (b : i<j) :
    loadedAt (form j m v) i=0 := by
  have l : (form j m v).length=5*j+5+v.length := by simp [form,bits];omega
  rw [loadedAt,if_neg (by unfold sentinel;omega)]
  apply distinct _ _
  intro r
  have h := r.isLt
  rw [get,Stripe.input,form,List.getElem?_append_left (by simp [bits] <;> omega),
    List.getElem?_append_left (by simp;omega),List.getElem?_replicate]
  simp [show 5*i+r.val<5*j by omega,mark]

theorem atHead (j : Nat) (m : Mask) (v : Word) (e : m≠0) : Event (board (form j m v)) j m := by
  have h : FirstGroup (form j m v) j := by
    refine ⟨?_,prior j m v,by rw [placed];exact e⟩
    simp [sentinel,form,bits]
    omega
  have z := found h
  rwa [placed] at z

end Rule30.ForwardLoom.Bobbin.Matrix
