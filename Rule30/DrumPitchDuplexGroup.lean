import Rule30.DrumPitchDuplexTable

/-! All pin readings and both Pitch lamp columns of one group. -/
namespace Rule30.DrumPitch.Carry.Duplex
open Packet Plan.Packed
open Recurrent (frame frame_add frame_zero toggle)
open DrumMirror.Rail (Held copies check shift shifted)
open Two.Feedback.Control.Dense (safe)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

variable {x : Row} {ys : List Nat} {u : Data} {g : Mode} {a r : Bool}

theorem shiftGroup (h : Held x (cmd g++ys) 20 (source g u)) :
    Held (stepBy x 5) ys 20 (core u) := by
  have z := h.pass (safeCmd _) (routes g u)
  rw [sizeCmd] at z
  exact z

theorem transition (h : Held x (dock a r++ys) 20 (core u)) :
    Held (stepBy x 5) ys 20 (dest a r u) := by
  have z := h.pass (safeDock _ _) (rails a r u)
  rw [sizeDock] at z
  exact z

theorem cut (h : Held x (cmd g++ys) 20 (source g u)) (i : Nat) (l : i<5) :
    Held (stepBy x i) ((cmd g).drop (3*i)++ys) 20 (profile g u i) := by
  have d : ((cmd g).take (3*i)).all safe=true := by
    rw [List.all_eq_true]
    exact fun j hj => (List.all_eq_true.mp (safeCmd g)) _ (List.mem_of_mem_take hj)
  rw [← List.take_append_drop (3*i) (cmd g),List.append_assoc] at h
  have z := h.pass d (prefixCuts g u ⟨i,l⟩).1
  rw [List.length_take,sizeCmd,Nat.min_eq_left (by omega)] at z
  exact z

theorem pin (h : Held x (cmd g++ys) 20 (source g u)) (i : Nat) (l : i<5) :
    stepBy x i 11=(decide (i=0) && active g && front u) :=
  ((cut h i l).data 11 (by decide)).symm.trans (prefixCuts g u ⟨i,l⟩).2

theorem beam (h : Held x (cmd g++ys) 20 (source g u)) (i : Nat) (l : i<5) :
    probe (stepBy x i)=lampAt g u i := by
  have cl := cut h i l
  have length : 0<((cmd g).drop (3*i)).length := by rw [List.length_drop,sizeCmd];omega
  have d : ((cmd g).drop (3*i)).all safe=true := by
    rw [List.all_eq_true]
    exact fun j hj => (List.all_eq_true.mp (safeCmd g)) _ (List.mem_of_mem_drop hj)
  cases e : (cmd g).drop (3*i) with
  | nil => rw [e] at length;contradiction
  | cons q qs =>
    rw [e,List.all_cons,Bool.and_eq_true] at d
    rw [e,List.cons_append] at cl
    have z := ((cl.tape.next d.1).1.append cl.data).after (m:=23) 8 (by decide)
    rw [lampAt,e]
    exact (z 22 (by decide)).symm

theorem columns (h : Held x (cmd g++ys) 20 (source g u)) :
    probe (stepBy x 2)=false ∧ probe (stepBy x 4)=(lit g && front u) := by
  rw [beam h 2 (by decide),beam h 4 (by decide)]
  exact lamps _ _

end Rule30.DrumPitch.Carry.Duplex
