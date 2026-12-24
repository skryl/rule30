import Rule30.CouplerStripeSelectPulse

/-! No intervention takes place. Compare the 19 raw sites
six ticks before output with the two independently evolved parts. -/
namespace Rule30.WriteChain.Select
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right)

variable {x : Row} {i : Int} {n : Nat} {r : Record} {b : Bool}

def incoming (x : Row) (i : Int) (n : Nat) := travel (bits x (port i n)) (delay n-6)

theorem Loaded.join (h : Loaded x i n r) :
    Match (right x (delay n-6)) i (meeting r (incoming x i n)) 19 := by
  have e := large n
  have g := h.transport (delay n-6) (Nat.le_refl _)
  rw [show port i n-2*↑(delay n-6:Nat)=i+12 by unfold port;omega] at g
  intro k u
  rw [meeting,Nat.testBit_or,Nat.testBit_shiftLeft]
  by_cases p : k<12
  · rw [decide_eq_false (by omega),Bool.false_and,Bool.or_false,h.approach k p]
  rw [bound _ _ _ (by omega) (width r),Bool.false_or,decide_eq_true (by omega),
    Bool.true_and,incoming,show i+↑k=i+12+↑(k-12:Nat) by omega,g _ (by omega)]

theorem Ready.write (h : Ready x i n r b) :
    Match (right x (delay n)) i (output r b) 7 := by
  have e := large n
  have z := (verified r b _ h.phase).1
  intro k u
  have w := sound h.loaded.join 6 k (by omega)
  rw [←Switch.Register.add,show delay n-6+6=delay n by omega] at w
  rw [←z,Nat.testBit_mod_two_pow,decide_eq_true u,Bool.true_and]
  exact w

theorem Ready.first (h : Ready x i n r b) :
    (∀t,t<delay n-5 → right x t (i+11)=false) ∧
    right x (delay n-5) (i+11)=true ∧ right x (delay n-5) (i+10)=(!b) := by
  have e := large n
  have u := (verified r b _ h.phase).2
  have p := sound h.loaded.join 1 11 (by decide)
  have q := sound h.loaded.join 1 10 (by decide)
  rw [←Switch.Register.add,show delay n-6+1=delay n-5 by omega] at p q
  refine ⟨?_,p.trans u.2,q.trans u.1⟩
  intro t l
  exact h.loaded.blank t _ (by omega) (by unfold port;omega)

theorem Ready.contact (h : Ready x i n r b) :
    Command (right x (delay n)) i (emit r b) ∧
    Window (right x (delay n)) i (left r b) (other r b) := by
  obtain ⟨a,c,d,e,f,g,k⟩ := result r b
  have z := (h.write 0 (by decide)).trans a
  rw [Int.natCast_zero,Int.add_zero] at z
  exact ⟨⟨z,(h.write 1 (by decide)).trans c⟩,(h.write 2 (by decide)).trans d,
    (h.write 3 (by decide)).trans e,(h.write 4 (by decide)).trans f,
    (h.write 5 (by decide)).trans g,(h.write 6 (by decide)).trans k⟩

end Rule30.WriteChain.Select
