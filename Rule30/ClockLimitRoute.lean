import Rule30.ClockLimitWord

/-!
A pulse moving through a repeated block travels 1,401 rays in
1,095 ticks. A delay of 306 ticks therefore moves the crossing of
a fixed station by precisely one block.
-/
namespace Rule30.ClockLimit
open ForwardLoom.Weave Block
open Ruler (frame)

theorem split {x : Row} {j : Int} {p : Nat} {a b : List Block}
    (h : Cold x j p (a++b)) :
    Cold x j p a ∧ Cold x (j-↑(width a)) (p+offset a) b := by
  induction a generalizing j p with
  | nil => simpa [Cold,width,offset] using h
  | cons c a ih =>
    rw [List.cons_append,Cold] at h
    obtain ⟨f,g⟩ := ih h.2
    rw [Cold,width,offset,show j-↑(span c+width a)=j-↑(span c)-↑(width a) by omega,
      ← Nat.add_assoc]
    exact ⟨⟨h.1,f⟩,g⟩

variable {x : Row} {j : Int} {a b : List Block} {s : Bool} {u : Nat}

theorem section_ready (h : Loaded x j (a++b)) (v : x (j+957)=s) (lt : u≤duration a s) :
    Cold (frame x u) (j-↑(width a)) (17+offset a+u) b := by
  obtain ⟨f,g⟩ := split h.1
  have y : Loaded x j a := ⟨f,h.2⟩
  exact g.wait (fun t ht => y.idle v (by omega))

theorem segment (h : Loaded x j (a++b)) (v : x (j+957)=s) :
    pulse (frame x (duration a s)) (j-↑(width a)) (state a s) :=
  (h.cross v).2

theorem more (m n : Nat) : train (m+n) = train m ++ train n := by
  unfold train
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show m+1+n=m+n+1 by omega,List.replicate_succ,ih,
      List.replicate_succ (n:=m),List.cons_append]

theorem counts (n : Nat) :
    width (train n) = 1401*n ∧ offset (train n) = 27*n ∧
    time (train n) false = 1095*n ∧ state (train n) false = false := by
  unfold train
  induction n with
  | zero => decide
  | succ n ih =>
    rw [List.replicate_succ,width,offset,time,state]
    simp only [show span weigh=1401 by rfl,show skew weigh=27 by rfl,
      show delay weigh false=1095 by rfl,show shift weigh false=false by rfl,ih.2.2.2]
    obtain ⟨h₁,h₂,h₃,_⟩ := ih
    rw [h₁,h₂,h₃]
    exact ⟨by omega,by omega,by omega,trivial⟩

end Rule30.ClockLimit
