import Rule30.DrumLatchTable

/-! Uniform packet and lamp facts at each ordinary 39-tick block. -/
namespace Rule30.DrumLatch
open Packet Plan.Packed
open Two.Feedback
open DrumMirror.Rail (Held)
open Recurrent (frame)
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def tap (x : Row) := x 2
def light (x : Row) := run x 8 2
def jump (x : Row) := frame x 3
def packet (x : Row) (s : Fin 5) := Has x 3 8 (Five.packet s)
def Block (x : Row) (v : Bool) :=
  tap x=v ∧ ∀ s, packet x s → light x=(!v && decide (s=4)) ∧ packet (jump x) (Five.act v s)

variable {g : Fin 7} {b : Bool} {x : Row} {ys : List Nat}

theorem incoming (h : Has x 0 11 (source g b)) : packet x (phase g b) := by
  intro i l
  rw [← (table g b).2.2.1 ⟨i,l⟩,h _ (by change 3+i<11;omega)]
  congr 1
  change (0:Int)+↑(3+i:Nat)=3+↑i
  omega

theorem outgoing (h : Has x 0 11 (dest g b)) : packet x (Five.act (pin g b) (phase g b)) := by
  intro i l
  rw [← (table g b).2.2.2 ⟨i,l⟩,h _ (by change 3+i<11;omega)]
  congr 1
  change (0:Int)+↑(3+i:Nat)=3+↑i
  omega

theorem lit (h : Held x (cmd g++ys) 11 (source g b)) : light x=lamp g b := by
  have q := safeCommands g
  have l := length g
  have u := h.tape
  cases e : cmd g with
  | nil => rw [e] at l;contradiction
  | cons a qs =>
    rw [e,List.cons_append] at u
    rw [e,List.all_cons,Bool.and_eq_true] at q
    have d := ((u.next q.1).1.append h.data).after (m:=14) 8 (by decide)
    have t := (table g b).2.1
    rw [launch,e] at t
    exact (d 13 (by decide)).symm.trans t

theorem step (h : Held x (cmd g++ys) 11 (source g b)) :
    Block x (pin g b) ∧ Held (jump x) ys 11 (dest g b) := by
  have z := h.pass (safeCommands g) (outputs g b)
  rw [length g] at z
  refine ⟨⟨(h.data 2 (by decide)).symm.trans (table g b).1,?_⟩,z⟩
  intro s v
  have e : s=phase g b := unique _ _ fun i =>
    (v _ i.isLt).trans (incoming h.data _ i.isLt).symm
  rw [e]
  refine ⟨?_,outgoing z.data⟩
  rw [lit h,lamp]
  rw [show (phase g b==4)=decide (phase g b=4) from
    (show ∀ s : Fin 5,(s==4)=decide (s=4) by decide) _]

end Rule30.DrumLatch
