import Rule30.TransitWakeMemory

/-!
Every protected bit has two identical pulse cells and a permanent
zero guard in front of it. The pulse updates the bit by a physical
XOR. Once the following cell is armed, the new value also drives an
inverted copy and a controlled reset in the next two cells.
-/
namespace Rule30.Transit.Wake
open Carrier (ray Agree)
open Center (Edge)

variable {x y : Row} {a j : Int} {p t i : Nat}

theorem Rail.twin (h : Rail x p j) (t : Nat) : ray x t (j-3)=ray x t (j-2) := by
  have eq := h.guard (t+1)
  rw [Carrier.advance,h.guard,show j-1-2=j-3 by omega,show j-1-1=j-2 by omega] at eq
  exact (show ∀ a b : Bool, localRule a b false=false → a=b by decide) _ _ eq

theorem Rail.write (h : Rail x p j) (t : Nat) :
    ray x (t+1) j=(ray x t j ^^ ray x t (j-2)) := by
  rw [Carrier.advance,h.guard]
  simp [localRule,Bool.xor_comm]

theorem Rail.enable (h : Rail x p j) (t : Nat) :
    ray x (t+1) (j+1)=(ray x t j || ray x t (j+1)) := by
  rw [Carrier.advance,show j+1-2=j-1 by omega,h.guard,Int.add_sub_cancel]
  simp [localRule]

theorem Rail.armed (h : Rail x p j) (t : Nat) (le : p<t) : ray x t (j+1)=true := by
  have holds (u : Nat) (hi : u≤t) (g : ray x u (j+1)=true) : ray x t (j+1)=true := by
    clear le
    induction hi with
    | refl => exact g
    | step _ ih => rw [h.enable,ih,Bool.or_true]
  cases e : ray x 0 j
  · apply holds (p+1) (by omega)
    rw [h.enable,show p=0+p by omega,h.flip,e];rfl
  apply holds (0+1) (by omega)
  rw [h.enable,e];rfl

structure Armed (x : Row) (p : Nat) (j : Int) : Prop extends Rail x p j where
  high : x (j+1)=true

theorem Armed.next (h : Armed x p j) : Armed (ray x 1) p j := by
  refine ⟨h.later 1,?_⟩
  rw [show 1=0+1 by rfl,h.enable,start,h.high,Bool.or_true]

theorem Armed.later (h : Armed x p j) (t : Nat) : Armed (ray x t) p j := by
  induction t with
  | zero => rw [start];exact h
  | succ t ih => rw [Carrier.add];exact ih.next

theorem Rail.arm (h : Rail x p j) (t : Nat) (le : p<t) : Armed (ray x t) p j :=
  ⟨h.later t,h.armed t le⟩

theorem Armed.copy (h : Armed x p j) (t : Nat) :
    ray x (t+1) (j+2)= !ray x t j := by
  rw [Carrier.advance,Int.add_sub_cancel,show j+2-1=j+1 by omega,(h.later t).high]
  simp [localRule]

theorem Armed.control (h : Armed x p j) (t : Nat) :
    ray x (t+2) (j+3)=(ray x t j && !ray x (t+1) (j+3)) := by
  rw [Carrier.advance,show j+3-2=j+1 by omega,show j+3-1=j+2 by omega,
    (h.later (t+1)).high,h.copy t]
  exact (show ∀ a b : Bool, localRule true (!a) b=(a && !b) by decide) _ _

theorem Armed.step (h : Armed x p j) (t : Nat) :
    let d := ray x t j
    let u := ray x t (j-2)
    ray x t (j-3)=u ∧ ray x t (j-1)=false ∧
      ray x (t+1) j=(d ^^ u) ∧ ray x (t+2) (j+2)= !(d ^^ u) ∧
      ray x (t+3) (j+3)=((d ^^ u) && !ray x (t+2) (j+3)) :=
  ⟨h.twin t,h.guard t,h.write t,by rw [h.copy (t+1),h.write],
    by rw [h.control (t+1),h.write]⟩

theorem armed (e : Edge x a) (le : cost (2^i)+2^i<t) :
    Armed (ray x t) (2^i) (tap x a i) := by
  have pos := Nat.two_pow_pos i
  have h := (ready e i).arm (t-cost (2^i)) (by omega)
  rwa [← Carrier.add,Nat.add_sub_cancel' (show cost (2^i)≤t by omega)] at h

end Rule30.Transit.Wake
