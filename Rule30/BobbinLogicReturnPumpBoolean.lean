import Rule30.BobbinLogicReturnPumpPeriod

/-! The same obstruction defeats any finite Boolean combination of
context-free languages. It even permits a different arbitrary truth
table at each internal node of the combination. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Pump
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

inductive Combination : (Word → Prop) → Prop
  | base {L} (h : ContextFree L) : Combination L
  | gate {L K R} (f : Prop → Prop → Prop) (h : ∀w, R w ↔ f (L w) (K w))
      (u : Combination L) (v : Combination K) : Combination R

theorem ofGrammar {q : Nat} (g : CFG q) : Combination g.language :=
  .base ⟨_,g.normal,CFG.normal_form g⟩

theorem Combination.stable {L : Word → Prop} (h : Combination L) :
    ∃p, 0<p ∧ Stable p L := by
  induction h with
  | base a => exact Pump.stable a
  | gate f a _ _ ih jh =>
    obtain ⟨p,x,h⟩ := ih
    obtain ⟨q,y,g⟩ := jh
    refine ⟨p*q,Nat.mul_pos x y,?_⟩
    intro w
    obtain ⟨i,r⟩ := h.times q w
    obtain ⟨j,s⟩ := g.times p w
    rw [Nat.mul_comm q p] at s
    refine ⟨max i j,?_⟩
    intro n l
    rw [a,a,propext (r n (by omega)),propext (s n (by omega))]

theorem noPeriod (b : Bool) (p : Nat) (a : 0<p) : ¬Stable p (outcome b) := by
  intro h
  let w := (control b p).flatMap Gate.slot
  obtain ⟨n,g⟩ := h w
  have l : n≤count p n := Nat.le_of_lt (tall _ _)
  have start : outcome b (copies (count p n) w) := by
    have t := (decision b (yes p n)).mpr rfl
    rw [raw] at t
    exact t
  have live (i : Nat) : outcome b (copies (count p n+p*i) w) := by
    induction i with
    | zero => simpa using start
    | succ i ih =>
      rw [Nat.mul_succ,←Nat.add_assoc]
      exact (g _ (by omega)).mp ih
  obtain ⟨i,_,_,z⟩ := no p n p a (Nat.lt_pow_self (by decide))
  have e := decision b z
  rw [raw] at e
  exact Bool.false_ne_true (e.mp (live i))

theorem outside (b : Bool) : ¬Combination (outcome b) := by
  intro h
  obtain ⟨p,a,r⟩ := h.stable
  exact noPeriod b p a r

theorem beyond : ¬Combination exhausts ∧ ¬Combination (fun w => ¬exhausts w) :=
  ⟨outside true,outside false⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Pump
