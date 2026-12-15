import Rule30.TwoSixLogVerify

/-!
An executable backwards audit. Parse the last record and remove
it, checking the finite sweep against its predecessor. The input
and final records are recovered from the log itself.
-/
namespace Rule30.Two.Six.Log
open Ray (Table)

def clean {m : Nat} (z : Entry m) :=
  decide (0<z.2.length) && z.2.all (fun d => decide (d<6))

def tailBefore {m : Nat} (w : List Nat) (z : Entry m) :=
  w.take (w.length-(raw z).length)

def audit {m : Nat} (p : Table m) (w : List Nat) : Nat → Option (Entry m × Entry m)
  | 0 => none
  | k+1 =>
    let b := record m w
    let u := tailBefore w b
    if clean b ∧ u++raw b=w then
      if u=[] then some (b,b)
      else match audit p u k with
        | none => none
        | some (a,v) => if Finite.step p v=b then some (a,b) else none
    else none

variable {m k : Nat} {p : Table m} {a b : Entry m} {w : List Nat}

theorem clean_iff (z : Entry m) : clean z=true ↔ valid z := by
  simp only [clean,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,valid]
  apply and_congr_right
  intro _
  constructor
  · intro g i
    by_cases e : i<z.2.length
    · rw [data,List.getElem?_eq_getElem e,Option.getD_some];exact g _ (List.getElem_mem e)
    rw [data,List.getElem?_eq_none (by omega)];decide
  intro h d e
  obtain ⟨i,l,rfl⟩ := List.getElem_of_mem e
  have u := h i
  rw [data,List.getElem?_eq_getElem l,Option.getD_some] at u
  exact u

theorem before (w : List Nat) (z : Entry m) : tailBefore (w++raw z) z=w := by
  rw [tailBefore,List.length_append,Nat.add_sub_cancel,List.take_left]

theorem auditable (g : valid b) (h : closed w) (p : Table m) (k : Nat) :
    audit p (w++raw b) (k+1)=
      if w=[] then some (b,b)
      else match audit p w k with
        | none => none
        | some (u,v) => if Finite.step p v=b then some (u,b) else none := by
  simp only [audit,recovered h g,before,show clean b=true from (clean_iff _).mpr g,
    and_self,if_true]

theorem audit_sound (h : audit p w k=some (a,b)) :
    valid a ∧ Certificate p a b w := by
  induction k generalizing w a b with
  | zero => contradiction
  | succ k ih =>
    rw [audit] at h
    split at h
    next u =>
      have g := (clean_iff _).mp u.1
      have e := u.2
      split at h
      next q =>
        injection h with h
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
        rw [q,List.nil_append] at e
        have f : Certificate p (record m w) (record m w) (raw (record m w)) := .first
        rw [e] at f
        exact ⟨g,f⟩
      next _ =>
        split at h
        · contradiction
        next a' v eq =>
          split at h
          next r =>
            injection h with c
            obtain ⟨rfl,rfl⟩ := Prod.mk.inj c
            obtain ⟨d,f⟩ := ih eq
            have z := pair p v
            rw [r] at z
            have s := f.next z
            rw [e] at s
            exact ⟨d,s⟩
          contradiction
    contradiction

theorem Certificate.closed (h : Certificate p a b w) (g : Log.valid a) :
    Log.closed w ∧ 0<w.length := by
  induction h with
  | first => exact ⟨Log.closed.empty.more g,nonempty _⟩
  | @next b c w h f ih =>
    have u := h.valid g
    have v : Log.valid c := by rw [f.eq];exact u.step _
    exact ⟨ih.1.more v,by rw [List.length_append];have := nonempty c;omega⟩

theorem Certificate.audit (h : Certificate p a b w) (g : Log.valid a) (l : w.length≤k) :
    Log.audit p w k=some (a,b) := by
  induction h generalizing k with
  | first =>
    cases k with
    | zero => have := nonempty a;omega
    | succ k => exact (auditable g Log.closed.empty p k).trans (if_pos rfl)
  | @next b c w h f ih =>
    have v : Log.valid c := by rw [f.eq];exact (h.valid g).step _
    have ⟨z,b⟩ := h.closed g
    rw [List.length_append] at l
    have := nonempty c
    cases k with
    | zero => omega
    | succ k =>
      rw [auditable v z,if_neg (List.ne_nil_of_length_pos b),ih (by omega)]
      simp only [f.eq,if_true]

theorem audit_iff : audit p w w.length=some (a,b) ↔ valid a ∧ Certificate p a b w :=
  ⟨audit_sound,fun h => h.2.audit h.1 (Nat.le_refl _)⟩

end Rule30.Two.Six.Log
