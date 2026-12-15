import Rule30.QuickIslandsSignalResult

/-! Diagnostics at the register. Editing only site 7 does not
change either trace in the lead instruction. The enabled reply
in the same slot, if present, is then complemented. -/
namespace Rule30.Quick.Islands.Signal
open Decade (Rail)

variable {u : Row} {v : Bool} {r : Rail} {P : Plan} {i : Nat}

theorem first_rest (h : State (before passive r) v u) :
    sees (flip u) 15 restTrace ∧ State r v (run (flip u) 15) := by
  obtain ⟨x,g,rfl⟩ := h
  rw [flip_packed]
  have q := rest_edit g
  exact ⟨physical r q.legal (fun _ => restEdit_columns g),_,q.next,q.legal.final r⟩

theorem first_switch (h : State (before latch r) v u) :
    sees (flip u) 45 switchTrace ∧ State r (!v) (run (flip u) 45) := by
  obtain ⟨x,g,rfl⟩ := h
  rw [flip_packed]
  have q := switch_edit g
  exact ⟨physical r q.legal (fun _ => switchEdit_columns g),_,q.next,q.legal.final r⟩

theorem first_wait (h : State (before idle r) v u) :
    sees (flip u) 60 wait60 := by
  rw [idle,together,pair,together] at h
  obtain ⟨a,x⟩ := first_rest h
  have b := rest_step x
  have y := (pause x).2
  rw [←run_add] at y
  exact (a.add b).add (double_step y)

theorem first_lead (a : Bool) (h : State (before (start a) r) v u) :
    sees (flip u) 60 (lead a) := by
  cases a
  · exact first_wait h
  change State (before (chain latch passive) r) v u at h
  rw [together] at h
  obtain ⟨s,x⟩ := first_switch h
  exact s.add (rest_step x)

theorem first_slot (h : State (rail P i) v u) :
    sees (flip u) 240 (block (P i) (!v)) := by
  rw [unroll,Op.west,phase,together] at h
  exact (first_lead _ h).add (last180 _ (edited_write _ h).2)

theorem after_write (h : State (rail P i) v u) (q : (P i).second=false) :
    sees (flip (run u 60)) 180 (stack 120 (stack 60 wait60 wait60) wait60) := by
  rw [unroll,Op.west,phase,together] at h
  have x := (write _ h).2
  rw [q,test,if_neg (by decide),together,together] at x
  have y := (edited_idle x).2
  have z := (still y).2
  rw [←run_add] at z
  exact ((first_wait x).add (wait_step y)).add (wait_step z)

def switched (u : Row) (s : Nat) : Nat → Row := fun t =>
  if t<s then run u t else run (flip (run u s)) (t-s)

def result (P : Plan) (v : Bool) (i k : Nat) :=
  if k<i then reg P v k else !(reg P v k)

theorem shifted {s : Nat} (l : s≤240*(i+1)) (j : Nat) :
    switched u s (240*(i+1)+j)=run (switched u s (240*(i+1))) j := by
  rw [switched,if_neg (by omega),switched,if_neg (by omega),
    show 240*(i+1)+j-s=240*(i+1)-s+j by omega,run_add]

theorem rest_of_run {s : Nat} (h : State (rail P 0) v u)
    (a : 240*i≤s) (b : s≤240*(i+1))
    (c : State (rail P (i+1)) (!(reg P v (i+1))) (switched u s (240*(i+1))))
    (d : ∀ t<240, switched u s (240*i+t) 1=(block (P i) (!(reg P v i))).1.testBit t ∧
      switched u s (240*i+t) 2=(block (P i) (!(reg P v i))).2.testBit t) :
    series P (result P v i) (switched u s) := by
  intro k t l
  by_cases f : k<i
  · rw [result,if_pos f,switched,if_pos (by omega)]
    exact normal h _ _ l
  rw [result,if_neg f]
  by_cases eq : k=i
  · subst k
    exact d _ l
  obtain ⟨j,rfl⟩ : ∃ j,k=i+1+j := ⟨k-(i+1),by omega⟩
  rw [show 240*(i+1+j)+t=240*(i+1)+(240*j+t) by omega,shifted b,run_add]
  exact full (carry c j) _ l

theorem edit (h : State (rail P 0) v u) (i : Nat) :
    series P (result P v i) (switched u (240*i)) := by
  have y := at_slot h i
  apply rest_of_run h (by omega) (by omega)
  · have z := (edited_tick y).1
    rw [opposite,←reg] at z
    rw [switched,if_neg (by omega),show 240*(i+1)-240*i=240 by omega]
    exact z
  intro t l
  rw [switched,if_neg (by omega),Nat.add_sub_cancel_left]
  exact first_slot y _ l

theorem post_write (h : State (rail P 0) v u) (q : (P i).second=false) :
    series P (result P v i) (switched u (240*i+60)) := by
  have y := at_slot h i
  apply rest_of_run h (by omega) (by omega)
  · have z := (edit_output y q).2
    rw [←reg] at z
    rw [switched,if_neg (by omega),show 240*(i+1)-(240*i+60)=180 by omega,run_add]
    exact z
  intro t l
  simp only [block,q,slot,center,if_false,Bool.false_eq_true]
  by_cases f : t<60
  · rw [switched,if_pos (by omega),run_add]
    simp only [stack,earlier f]
    rw [unroll,Op.west,phase,together] at y
    exact lead_step _ y _ f
  have g : 60≤t := by omega
  rw [switched,if_neg (by omega),show 240*i+t-(240*i+60)=t-60 by omega,run_add]
  simp only [stack,later g]
  exact after_write y q _ (by omega)

end Rule30.Quick.Islands.Signal
