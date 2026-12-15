import Rule30.MotorSearchEncoding

/-! Twelve local certificates. Each code is the low 125 bits of the
payload at a reached instruction. The live word can be arbitrarily large. -/
namespace Rule30.Quick.Seven.Library.Steer.Motor.Loop.Search

def template (i : Fin 3) (p : Pair) : Nat :=
  if i=0 then
    if p.1 then
      if p.2 then 0x03eae3429da277e728e263d9c2bda047 else 0x1e24ff975570bb27700cd7a97a6e2047
    else
      if p.2 then 0x001cb93cdc92f6bdd4897e9771a62047 else 0x1330a77ea70211bc104e38e44fceb727
  else if i=1 then
    if p.1 then
      if p.2 then 0x06057c9a9f25940b9ad82f28bf9a92ed else 0x164b89790dfd54b9bcab35eccc9f8aed
    else
      if p.2 then 0x1f2cc5436e43d28c568916db764b8aed else 0x1f20523a6d3f46e4612688ccb1c49542
  else
    if p.1 then
      if p.2 then 0x11343dc41f7070a2ffc0266327a38aed else 0x16793adfb8ace08228f9f78a11268aed
    else
      if p.2 then 0x170d841cfd41b2bf0c4508cb81268aed else 0x15091e2f68be01476df19a022a72c06a

def delay (i : Fin 3) (p : Pair) : Nat :=
  if i=2 then 15 else if unequal p then (if i=0 then 13 else 15) else 12

set_option maxHeartbeats 2000000 in
private theorem table (i : Fin 3) (p : Pair) :
    template i p<2^125 ∧ fields (template i p)=convention p ∧
    delay i p≤15 ∧ ((occupied p=true ∨ i=2) →
      conclude (load (template i p)) (delay i p)=some (unequal p)) := by
  obtain ⟨l,r⟩ := p
  have e : i=0 ∨ i=1 ∨ i=2 := by revert i;decide
  rcases e with rfl|rfl|rfl <;> cases l <;> cases r <;> decide +kernel

variable {x : Nat} {i : Fin 3} {p : Pair}

theorem matching (h : x%2^125=template i p) : Aligned x p := by
  have t := table i p
  have low := h.trans (Nat.mod_eq_of_lt t.1).symm
  exact (fields_low low).trans t.2.1

theorem terminal (h : x%2^125=template i p) (e : occupied p=true ∨ i=2) :
    conclude (load x) (delay i p)=some (unequal p) := by
  have t := table i p
  have low := h.trans (Nat.mod_eq_of_lt t.1).symm
  exact (conclusion_low low t.2.2.1).trans (t.2.2.2 e)

private theorem last_steps :
    enabled (template 2 blank)=true ∧
    enabled (payload (template 2 blank))=true ∧
    enabled (payload (payload (template 2 blank)))=false := by decide +kernel

theorem exhaust (h : x%2^125=template 2 blank) :
    enabled x=true ∧ enabled (payload x)=true ∧ enabled (payload (payload x))=false := by
  have low := h.trans (Nat.mod_eq_of_lt (table 2 blank).1).symm
  exact ⟨(enabled_low (Triple.low _ (by decide) low)).trans last_steps.1,
    (enabled_low (Triple.truncate (Triple.low _ (by decide) low))).trans last_steps.2.1,
    (enabled_low (Triple.truncate (Triple.truncate (Triple.low _ (by decide) low)))).trans
      last_steps.2.2⟩

end Rule30.Quick.Seven.Library.Steer.Motor.Loop.Search
