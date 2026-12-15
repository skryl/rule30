import Rule30.TwoColumnTransferSix

/-!
When both directions transfer one-for-one, extra units on a
nonempty axis can follow a control path. Upon changing direction
the extra units must cross first, adding two steps apiece.
-/
namespace Rule30.Two.Column.Path.Transfer
open Reach
open Ray (Table Label State)
open Route (swapped exchange)
variable {m : Nat} {p : Table m} {s : State m} {h b i t : Nat} {q r : Label m}
variable {k j n d T : Nat}

variable {v : State m} {z : Label m}

def more (s : State m) (d : Nat) : State m := ⟨s.pc,s.x,s.y+d⟩

theorem Rate.loop (a : Rate p q 1) : ∃ i z, p q=.incX i ∧ p i=.decY q z := by
  obtain ⟨i,n,z,g,h,⟨_,rfl⟩|⟨e,_⟩⟩ := a.2
  · exact ⟨i,z,g,h⟩
  contradiction

theorem Rate.reverse (a : Rate (swapped p) r 1) :
    ∃ j z, p r=.incY j ∧ p j=.decX r z := by
  obtain ⟨j,z,d,e⟩ := a.loop
  refine ⟨j,z,?_,?_⟩
  · cases f : p r <;> simp [swapped,f] at d <;> simp [d]
  cases f : p j <;> simp [swapped,f] at e <;> simp [e]

theorem Rate.only (a : Rate (swapped p) r 1) (l : p q=.incY z) (e : p z≠.halt) :
    q=r := by
  refine a.1 _ _ (by simp [swapped,l] : swapped p q=.incX z) ?_
  cases f : p z <;> simp [swapped,f] <;> contradiction

theorem bridge (f : p r=.incY q) (g : p q=.decX r z) (t : s.pc=r) (d : Nat) :
    stateAt p (Height.up s d) (2*d)=more s d := by
  induction d generalizing s with
  | zero => simp [Height.up,more,stateAt,iterateSource]
  | succ d ih =>
    rw [show 2*(d+1)=2+(2*d) by omega,Height.add]
    have step2 : stateAt p (Height.up s (d+1)) 2=Height.up (more s 1) d := by
      change step p (step p (Height.up s (d+1)))=_
      simp [step,Height.up,more,t,f,g,←Nat.add_assoc]
    rw [step2,ih (s:=more s 1) t]
    simp [more,Nat.add_right_comm,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

def carries (p : Table m) (q : Label m) (s : State m) :=
  0<s.x ∧ (s.y=0 ∨ s.pc=q ∨ ∃ z, p s.pc=.decY q z)

def linked (p : Table m) (q r : Label m) (s v : State m) (d : Nat) :=
  (carries p q s ∧ v=Height.up s d) ∨
  (carries (swapped p) r (exchange s) ∧ v=more s d)

theorem linked.pc (g : linked p q r s v d) : v.pc=s.pc := by
  rcases g with ⟨_,rfl⟩|⟨_,rfl⟩ <;> rfl

theorem linked.flip (g : linked p q r s v d) :
    linked (swapped p) r q (exchange s) (exchange v) d := by
  rw [linked,involution]
  rcases g with ⟨k,rfl⟩|⟨k,rfl⟩
  · exact Or.inr ⟨k,rfl⟩
  exact Or.inl ⟨k,rfl⟩

theorem keep (a : Rate p q 1) (g : carries p q s) (l : ¬stopped p (step p s))
    (u : 0<(step p s).x+(step p s).y) (b : ∀ i, p s.pc≠.incY i) :
    carries p q (step p s) := by
  obtain ⟨x,y⟩ := g
  obtain ⟨i,z,f,w⟩ := a.loop
  cases e : p s.pc with
  | incX j =>
    have t := a.1 _ j e (by simpa [stopped,step,e] using l)
    rw [t,f] at e
    cases Instr.incX.inj e
    rw [show step p s=⟨i,s.x+1,s.y⟩ by simp [step,t,f]]
    exact ⟨by simp,Or.inr (Or.inr ⟨z,w⟩)⟩
  | incY j => exact False.elim (b _ e)
  | decX j k =>
    have b0 : s.y=0 := by
      rcases y with y|y|⟨z,y⟩
      · exact y
      · rw [y,f] at e;contradiction
      rw [y] at e;contradiction
    simp [step,e,Nat.ne_of_gt x,b0,carries] at u ⊢
    omega
  | decY j k =>
    by_cases t : s.y=0
    · simp [carries,step,e,t,x]
    have y0 : j=q := by
      rcases y with y|y|⟨z,y⟩
      · contradiction
      · rw [y,f] at e;contradiction
      rw [e] at y
      exact (Instr.decY.inj y).1
    simp [carries,step,e,t,x,y0]
  | halt => rw [show step p s=s by simp [step,e]];exact ⟨x,y⟩

end Rule30.Two.Column.Path.Transfer
