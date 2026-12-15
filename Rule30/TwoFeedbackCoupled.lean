import Rule30.TwoFeedbackCoupledGate

/-!
The Y decision grants or cancels two X credits. Both registers reuse
the same encoding on every return. The intervention changes one
credit-enable cell while preserving Y and the full unused tape.
-/
namespace Rule30.Two.Feedback.Coupled
open Quad Quad.Station Recurrent Wall

def consume (k : Nat) := if k=0 then 1 else k-1

theorem write (h : Nat) (l : Level) (a : allowed h l) (e : Bool) :
    Y (h-1) (out h l e)=consume (Y h l) ∧
    high (out h l e)=((high l ^^ decide (Y h l=0)) ^^ e) := by
  cases h with
  | zero => clear a; decide +revert +kernel
  | succ h =>
    have f : ∀ j : Level, low j=false → j=0 ∨ j=2 := by decide +kernel
    rcases f l (a.resolve_left (by omega)) with rfl|rfl <;> cases e <;>
      simp [Y,consume,high,low,out,select,Quad.written,empty,level,flipped] <;> decide

theorem enable (h : Nat) (l : Level) :
    decide (Quad.amount h l=0)=(!high l && decide (Y h l=0)) := by
  cases h with
  | zero => decide +revert +kernel
  | succ h => simp [Quad.amount,Y]

variable {r : Row} {d h n : Nat} {l : Level}

theorem wires (a : Live r (n+1) h l d) (e : Bool) :
    run r 201 (-20)=(!high l && decide (Y h l=0)) ∧
    Quad.resume (Quad.branch r e) 42=Quad.branch r e (-23) ∧
    (!Quad.resume (Quad.branch r e) 78)=(Quad.branch r e (-13) ^^ Quad.branch r e (-20)) := by
  rw [← enable]
  exact a.ready.decision e

theorem transfer (a : Live r (n+1) h l d) (e : Bool) :
    Live (Quad.resume (Quad.branch r e)) n (h-1) (out h l e) d ∧
    X n (out h l e)=n+2*((high l ^^ decide (Y h l=0)) ^^ e).toNat ∧
    Y (h-1) (out h l e)=consume (Y h l) := by
  obtain ⟨f,g⟩ := write h l a.ready.valid e
  exact ⟨a.feedback e,by rw [X,g],f⟩

theorem split (n h : Nat) (l : Level) :
    Y h (flipped l)=Y h l ∧
    (X n (flipped l)=X n l+2 ∨ X n l=X n (flipped l)+2) ∧
    high (flipped l)=(!high l) := by
  have f : ∀ j, low (flipped j)=low j ∧ high (flipped j)=(!high j) := by decide +kernel
  simp only [X,Y,(f l).1,(f l).2]
  cases high l <;> simp

/-- At the same absolute time on the two orbits, Y agrees and X
differs by exactly two, through the last launch inclusive. -/
theorem later (a : Live r (n+1) h l d) (k : Nat) (u : k≤n) :
    ∃ b, Live (frame (Quad.resume (Quad.branch r false)) (42*k)) (n-k) (h-1-k) b d ∧
      Live (frame (Quad.resume (Quad.branch r true)) (42*k)) (n-k) (h-1-k) (flipped b) d ∧
      Y (h-1-k) (flipped b)=Y (h-1-k) b ∧
      (X (n-k) (flipped b)=X (n-k) b+2 ∨ X (n-k) b=X (n-k) (flipped b)+2) := by
  obtain ⟨b,f,g⟩ := a.ready.persistent k u
  have p := (a.feedback false).visit k u
  obtain ⟨_,_,q,_,_⟩ := p
  obtain ⟨s,t,_⟩ := split (n-k) (h-1-k) b
  exact ⟨b,⟨f,q.space⟩,⟨g,q.space⟩,s,t⟩

theorem final_test (a : Live r (n+1) h l d) :
    run (frame (Quad.resume (Quad.branch r true)) (42*n)) 90 53 =
    !run (frame (Quad.resume (Quad.branch r false)) (42*n)) 90 53 := by
  obtain ⟨b,f,g,_,v⟩ := later a n (Nat.le_refl n)
  rw [(tests g.ready).1,(tests f.ready).1]
  simp only [Nat.sub_self,X,Nat.zero_add] at v ⊢
  cases f₁ : high b <;> cases f₂ : high (flipped b) <;> simp [f₁,f₂] at v ⊢

end Rule30.Two.Feedback.Coupled
