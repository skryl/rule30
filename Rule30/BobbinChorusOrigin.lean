import Rule30.BobbinChorusWindow

/-! Every selected high has a unique producing command and remains at its moving offset through the read. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Chorus
open HiddenTile.Ivy.Fifo (Word line)
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Queue.Binary (age body)
open Queue.Tower.Sentry.Canal hiding First first
open Watched.Control.Motion.Vault.Ray (walk)
open Ruler (frame)
open Crossing (pin due point physical)
open Echo (actual carrier site tick)
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

variable {x y : Row} {w : Word} {i j k m n p r s t d : Nat}

def Born (i k p j : Nat) :=
  p<i ∧ Seam.Child (Pin.input true true) p j (i+k) ∧
    (Pin.tape (p+1))[i+k-(p+1)]?=some true

theorem origin (h : (Pin.tape i)[k]?=some true) (u : 3≤i+k) :
    ∃ p j, Born i k p j := by
  induction i generalizing k with
  | zero =>
    rw [List.getElem?_eq_none (by change 3≤k;omega)] at h
    contradiction
  | succ i ih =>
    cases e : Pin.tape i with
    | nil => exact False.elim (Seam.live Pin.grows i e)
    | cons b w =>
      have f : Pin.tape (i+1)=w++if b then birth (Fifo.phase i) else [] :=
        Seam.transition _ _ e
      have g := h
      rw [f] at g
      by_cases v : k<w.length
      · rw [List.getElem?_append_left v] at g
        obtain ⟨p,j,z,r,s⟩ := ih (k:=k+1) (by rw [e,List.getElem?_cons_succ,g]) (by omega)
        exact ⟨p,j,by omega,by rw [show i+1+k=i+(k+1) by omega];exact r,
          by rw [show i+1+k=i+(k+1) by omega];exact s⟩
      rw [List.getElem?_append_right (by omega)] at g
      cases b
      · simp at g
      refine ⟨i,k-w.length,by omega,⟨by unfold Pin.tape at e;rw [e];rfl,g,?_⟩,?_⟩
      · unfold Seam.child Pops.frontier
        unfold Pin.tape at e
        rw [e,List.length_cons]
        omega
      rw [Nat.add_sub_cancel_left]
      exact h

theorem born (h : pending i k) :
    ∃ p j, 2≤p ∧ Born i k p j ∧
      ∀ u v, Seam.Child (Pin.input true true) u v (i+k) → u=p ∧ v=j := by
  obtain ⟨l,g,e,_⟩ := h
  obtain ⟨p,j,s,z,r⟩ := origin e (by omega)
  refine ⟨p,j,?_,⟨s,z,r⟩,fun u v f => f.unique z⟩
  by_cases t : p<2
  · have a := Nat.lt_of_lt_of_le z.between.2.2 (Pops.frontier.mono _ t)
    have b : Pops.frontier (Pin.input true true) 2=13 := by decide +kernel
    omega
  omega

theorem retained (h : (Pin.tape i)[k]?=some true) (e : j≤k) :
    (Pin.tape (i+j))[k-j]?=some true := by
  induction j with
  | zero => exact h
  | succ j ih =>
    have g := ih (by omega)
    cases f : Pin.tape (i+j) with
    | nil => rw [f] at g;simp at g
    | cons b w =>
      rw [f,show k-j=k-(j+1)+1 by omega,List.getElem?_cons_succ] at g
      have v := (List.getElem?_eq_some_iff.mp g).choose
      unfold Pin.tape at f ⊢
      rw [←Nat.add_assoc,Seam.transition _ _ f,List.getElem?_append_left v,g]

theorem heard (h : pending i k) :
    ∃ v,Pin.tape (i+k)=true::v := by
  have e := retained h.2.2.1 (Nat.le_refl k)
  rw [Nat.sub_self] at e
  cases g : Pin.tape (i+k) with
  | nil => rw [g] at e;cases e
  | cons b w =>
    rw [g] at e
    simp at e
    exact ⟨w,by rw [e]⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Chorus
