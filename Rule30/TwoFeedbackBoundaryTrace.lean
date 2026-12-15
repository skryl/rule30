import Rule30.TwoFeedbackBoundaryInput

/-!
All three flags are sampled on the same uninterrupted board at
any requested pass. An isolated edit is propagated to the end
of the physical board, including the fixed detector. On a scheduled
transfer the comparison run has a direct source interpretation.
-/
namespace Rule30.Two.Feedback.Control.Boundary
open Recurrent Wall

variable {Q : Type} (p : Schedule Q) (q : Q)

def visit (y : Nat) : Nat → Word × Q × Nat
  | 0 => ([],q,y)
  | n+1 =>
    let (u,j,v) := visit y n
    (u++code p j (v-3),p.next j,update p j v)

private theorem next_y (y : Nat) :
    cap (update p q y)=send p q (y-3) (cap y) ∧ update p q y-3=y-3-1 := by
  have a := balance p q (split_y y).1
  rw [(split_y y).2] at a
  rw [a]
  have b := (transfer p q (split_y y).1).1
  refine ⟨(cap_value b).1,?_⟩
  unfold value
  rcases b with h|h
  · omega
  rw [h]
  omega

theorem before (x y n : Nat) (h : n≤x) :
    let (u,j,v) := visit p q y n
    words p q x y=u++words p j (x-n) v ∧ eval u (cap y)=cap v := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    have g := ih (by omega)
    rw [visit]
    cases e : visit p q y n with
    | mk u jv =>
      rcases jv with ⟨j,v⟩
      rw [e] at g
      obtain ⟨a,b⟩ := g
      refine ⟨?_,?_⟩
      · change _=(u++code p j (v-3))++words _ _ _ _
        rw [a,show x-n=x-(n+1)+1 by omega,words,trace,List.append_assoc,words,(next_y p j v).2]
      change eval (u++code p j (v-3)) (cap y)=_
      rw [compose,b,(code_ok _ _ _ _).2.2,(next_y p j v).1]

/-- Three physical observations and the result of editing just the
third. No clock, packet or part of either unary track is restored. -/
theorem any_test (x y n : Nat) (h : n≤x) :
    let (u,j,v) := visit p q y n
    let w := words p j (x-n) v
    let r := (encoding p q).row (input x y)
    let d := padding p q x y
    let c : Int := 6*↑(distance w d)
    run r (546*u.length) (c-1598)=decide (n=x) ∧
    run r (546*u.length) (c-1)=decide (v≤3) ∧
    run r (546*u.length+1) (c+72)=decide (v=0) ∧
    (detector.eventually (interrupt r u w d) ↔ result p j (v-3) (cap v+2) (x-n)=true) := by
  have b := before p q x y n h
  cases e : visit p q y n with
  | mk u jv =>
    rcases jv with ⟨j,v⟩
    rw [e] at b
    obtain ⟨a,c⟩ := b
    have z : ∀ b : Bool, pair false (!b)=0 ↔ b=true := by decide
    have f := compiled (words p q x y) (cap y)
    rw [launch,padding,a]
    rw [a] at f
    obtain ⟨s,t⟩ := f.visit
    rw [c] at s
    obtain ⟨m,k,_⟩ := observations p (q:=j) (x:=x-n) s (split_y v).1
    have g := f.any_pass (by unfold words;have := length p j (x-n) (v-3);omega)
      (by unfold words;rw [output,(read_bits _ _).1])
    rw [c] at g
    have r := g.2
    unfold words at r
    rw [output,z] at r
    refine ⟨?_,?_,?_,r⟩
    · rw [t]
      unfold board place
      rw [show 6*↑(distance (words p j (x-n) v) (delay (u++words p j (x-n) v)))-1598-
          6*↑(distance (words p j (x-n) v) (delay (u++words p j (x-n) v)))=(-1598:Int) by omega,
        m]
      exact Bool.eq_iff_iff.mpr (by simp;omega)
    · rw [t]
      unfold board place
      rw [show 6*↑(distance (words p j (x-n) v) (delay (u++words p j (x-n) v)))-1-
          6*↑(distance (words p j (x-n) v) (delay (u++words p j (x-n) v)))=(-1:Int) by omega,
        k]
      exact Bool.eq_iff_iff.mpr (by simp;omega)
    exact g.1.trans (Bool.eq_iff_iff.mpr (by simp [cap,Fin.ext_iff] <;> omega))

theorem counterfactual (x y n : Nat) (h : n≤x) :
    let (u,j,v) := visit p q y n
    let w := words p j (x-n) v
    let r := (encoding p q).row (input x y)
    v≤3 → (detector.eventually (interrupt r u w (padding p q x y)) ↔
      Halts (Two.step (program p)) (stopped (program p)) (source j (x-n) (cap v+2).val)) := by
  have b := any_test p q x y n h
  cases e : visit p q y n with
  | mk u jv =>
    rcases jv with ⟨j,v⟩
    rw [e] at b
    intro g
    have t := b.2.2.2
    rw [show v-3=0 by omega,agrees p j (Or.inl rfl),value,Nat.zero_add,← classification] at t
    exact t

end Rule30.Two.Feedback.Control.Boundary
