import Rule30.DrumPitchTable

/-! Uniform packet and lamp facts at each ordinary 39-tick block. -/
namespace Rule30.DrumPitch
open Packet Plan.Packed
open Two.Feedback
open DrumMirror.Rail (Held)
open Recurrent (frame)
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def tap (x : Row) := x 3
def light (x : Row) := run x 8 3
def jump (x : Row) := frame x 3
def packet (x : Row) (s : Fin 5) := Has x 4 8 (Five.packet s)
def Block (x : Row) (v : Bool) :=
  tap x=v ∧ ∀ s, packet x s → light x=(!v && decide (s=4)) ∧ packet (jump x) (Five.act v s)

variable {g : Fin 8} {b : Bool} {x : Row} {ys : List Nat}

theorem incoming (h : Has x 0 12 (source g b)) : packet x (phase g b) := by
  intro i l
  rw [← (table g b).2.2.1 ⟨i,l⟩,h _ (by change 4+i<12;omega)]
  congr 1
  change (0:Int)+↑(4+i:Nat)=4+↑i
  omega

theorem outgoing (h : Has x 0 12 (dest g b)) : packet x (goal g b) := by
  intro i l
  rw [← (table g b).2.2.2 ⟨i,l⟩,h _ (by change 4+i<12;omega)]
  congr 1
  change (0:Int)+↑(4+i:Nat)=4+↑i
  omega

theorem lit (h : Held x (cmd g++ys) 12 (source g b)) : light x=lamp g b := by
  have q := safeCommands g
  have l := length g
  have u := h.tape
  cases e : cmd g with
  | nil => rw [e] at l;contradiction
  | cons a qs =>
    rw [e,List.cons_append] at u
    rw [e,List.all_cons,Bool.and_eq_true] at q
    have d := ((u.next q.1).1.append h.data).after (m:=15) 8 (by decide)
    have t := (table g b).2.1
    rw [launch,e] at t
    exact (d 14 (by decide)).symm.trans t

theorem pass (h : Held x (cmd g++ys) 12 (source g b)) :
    Held (jump x) ys 12 (dest g b) := by
  have z := h.pass (safeCommands g) (outputs g b)
  rw [length g] at z
  exact z

theorem step (l : g.val<6) (h : Held x (cmd g++ys) 12 (source g b)) :
    Block x (pin g b) ∧ Held (jump x) ys 12 (dest g b) := by
  have z := h.pass (safeCommands g) (outputs g b)
  rw [length g] at z
  refine ⟨⟨(h.data 3 (by decide)).symm.trans (table g b).1,?_⟩,z⟩
  intro s v
  have e : s=phase g b := unique _ _ fun i =>
    (v _ i.isLt).trans (incoming h.data _ i.isLt).symm
  rw [e]
  have a := outgoing (g:=g) (b:=b) z.data
  rw [goal,if_pos l] at a
  refine ⟨?_,a⟩
  rw [lit h,lamp,if_neg (by simp;omega)]
  rw [show (phase g b==4)=decide (phase g b=4) from
    (show ∀ s : Fin 5,(s==4)=decide (s=4) by decide) _]

end Rule30.DrumPitch
