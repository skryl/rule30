import Rule30.GridRevisitVisitCommandBoard

/-!
The first missing high of the twelve-tick clock gives three lows.
This works from tick zero, on one ray immediately east of the
odometer and with no supplied instruction date.
-/
namespace Rule30.Grid.Revisit.Visit.Command
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Saturate
open TwentyThree.ArrayBit.Parallel.Ripple (history)
set_option maxHeartbeats 22000000
set_option maxRecDepth 13000
set_option Elab.async false
set_option exponentiation.threshold 2048

variable {x y : Tape} {n i j a r : Nat} {q : Phase4} {b : Bool}
variable {u : Opcode} {t : Nat}

def rhythm (t : Nat) := (0x669 : Nat).testBit (t%12)

theorem visible {p : Trace} (h : Future x (n+1) p) (l : t<p.length) :
    steps x t n=p[t].bit := by
  induction p generalizing x t with
  | nil => simp at l
  | cons q p ih =>
    obtain ⟨v,w⟩ := future_cons.mp h
    cases t with
    | zero =>
      change x n=q.bit
      rw [←v]
      exact (congrFun (RingScan.recover x) n).symm
    | succ t =>
      rw [List.getElem_cons_succ,show t+1=1+t by omega,steps_add]
      exact ih w (by simp at l;omega)

theorem cycle (h : Distance x (n+1) i) (l : t<12*i) :
    steps x t n=rhythm t := by
  induction i generalizing t x with
  | zero => omega
  | succ i ih =>
    rw [Nat.add_comm i 1] at h
    obtain ⟨g,z⟩ := h.split
    by_cases k : t<12
    · have u : Future x (n+1) history.reverse := g.future
      have e : ∀v : Fin 12,history.reverse[v.val].bit=rhythm v.val := by decide +kernel
      exact (visible u (by exact k)).trans (e ⟨t,k⟩)
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt k)
    rw [steps_add,ih z (by omega),rhythm,rhythm,show (12+r)%12=r%12 by omega]

theorem watch (h : Distance x (n+1) i) (m : Mark (steps x (12*i)) (n+1)
    (Field.register true++payload u)) (l : t≤12*i+9) :
    steps x t n=(rhythm t && decide (t<12*i+9)) := by
  by_cases k : t<12*i
  · rw [cycle h k,decide_eq_true (by omega),Bool.and_true]
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt k)
  have z := truncate (v:=Field.register true) m ⟨_,rfl⟩
  have f : ∀j : Fin 10,((Field.register true)[j.val]'(by
    rw [show (Field.register true).length=12 from rfl];exact Nat.lt_trans j.isLt (by decide))).bit =
    (rhythm j.val && decide (j.val<9)) := by decide +kernel
  rw [steps_add,visible z.future (by rw [show (Field.register true).length=12 from rfl];omega),
    f ⟨r,by omega⟩]
  simp only [rhythm,show (12*i+r)%12=r%12 by omega,Nat.add_lt_add_iff_left]

theorem pulse (i a : Nat) (u : Opcode) (l : t≤165+12*i) :
    steps (board i a u) t (atRay i-1)=(rhythm t && decide (t<165+12*i)) := by
  obtain ⟨g,m⟩ := arrive (by unfold Saturate.cut;omega) (loaded i a u).1 (loaded i a u).2
  have v : Saturate.cut i+252=atRay i-1+1 := by unfold atRay;omega
  rw [v] at g m
  rw [watch g m (by omega),show 12*(i+13)+9=165+12*i by omega]

end Rule30.Grid.Revisit.Visit.Command
