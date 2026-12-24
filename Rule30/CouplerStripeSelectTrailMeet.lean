import Rule30.CouplerStripeSelectTrailFront

/-! The next receiving word emits a second signal on rays 7 through 9. No assumption is made beyond the five inlet cells. -/
namespace Rule30.WriteChain.Select.Trail
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open Switch.Register (right advance start)

abbrev packet (b p : Bool) (v : Nat) :=
  v.testBit 7=(b && !p) ∧ v.testBit 8=(!p) ∧ v.testBit 9=b

theorem check (r : Record) (b p : Bool) (v : Nat) (h : phase b p v=true) :
    packet b p (evolve (meeting r v) 6) := by
  cases r
  cases b <;> cases p <;> simp [phase] at h
  · rcases h with h|h <;> subst v <;> decide +revert +kernel
  · rcases h with h|h <;> subst v <;> decide +revert +kernel
  · subst v;decide +revert +kernel
  subst v;decide +revert +kernel

variable {x : Row} {i : Int} {n : Nat} {r : Record} {b p q : Bool}

def incoming (x : Row) (i : Int) (n : Nat) := fly (bits x (port i n)) (delay n-6)

theorem join (h : Loaded x i n r) :
    Match (right x (delay n-6)) i (meeting r (incoming x i n)) 22 := by
  have e := large n
  have g := transport h (delay n-6) (Nat.le_refl _)
  rw [show port i n-2*↑(delay n-6:Nat)=i+12 by unfold port;omega] at g
  intro k u
  rw [meeting,Nat.testBit_or,Nat.testBit_shiftLeft]
  by_cases a : k<12
  · rw [decide_eq_false (by omega),Bool.false_and,Bool.or_false,h.approach k a]
  rw [bound _ _ _ (by omega) (width r),Bool.false_or,decide_eq_true (by omega),
    Bool.true_and,incoming,show i+↑k=i+12+↑(k-12:Nat) by omega,g _ (by omega)]

theorem signal (h : Ready x i n r b)
    (l : x (port i n+2)=p) (u : x (port i n+3)=p) (g : x (port i n+4)=false) :
    Tail (right x (delay n)) i b p := by
  have e := large n
  have a := check r b p _ (arrive h p l u g)
  have m := join h.loaded
  have f : Match (right x (delay n)) i (evolve (meeting r (incoming x i n)) 6) 10 := by
    intro k j
    have w := sound m 6 k (by omega)
    rw [←Switch.Register.add,show delay n-6+6=delay n by omega] at w
    exact w
  exact ⟨(f 7 (by decide)).trans a.1,(f 8 (by decide)).trans a.2.1,
    (f 9 (by decide)).trans a.2.2⟩

end Rule30.WriteChain.Select.Trail
