import Rule30.DoubleRelayRenewPin

/-! The all-ones pair refills. Every other pair drains after the six
payload positions. The natural empty/nonempty contact can be changed
in either direction, with no change of the programmed command tape. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Admission.Fresh.Renew
open Two.Feedback Control Routing.Op Ruler
set_option Elab.async false

def route : Route := fun z => if z=both then some both else none

variable (s : Supply)

theorem productive (k : Nat) : spin route both k=some both := by
  induction k with
  | zero => rfl
  | succ k ih => rw [spin,ih];rfl

theorem choose (z : Bits) (k : Nat) :
    spin route z k=none ↔ z≠both ∧ 0<k := by
  by_cases a : z=both
  · rw [a,productive];simp
  have drain (i : Nat) : spin route z (i+1)=none := by
    induction i with
    | zero => exact if_neg a
    | succ i ih => rw [spin,ih];rfl
  cases k with
  | zero => simp [spin]
  | succ i => rw [drain];simp [a]

theorem emptyAt (z : Bits) (i : Nat) :
    CTS.halted (source s route z i) ↔ z≠both ∧ phases s.later≤i := by
  have e := empty s route z (i/phases s.later) (i%phases s.later) (Nat.mod_lt _ (Dial.pos s))
  rw [Nat.div_add_mod,choose] at e
  rw [e]
  refine and_congr_right' ⟨?_,fun l => Nat.div_pos l (Dial.pos s)⟩
  intro l
  apply Nat.le_of_not_gt
  intro a
  rw [Nat.div_eq_of_lt a] at l
  omega

theorem emptyWord (z : Bits) (i : Nat) :
    (source s route z i).tape=[] ↔ z≠both ∧ phases s.later≤i := emptyAt _ _ _

theorem normal (z : Bits) (t : Nat) :
    Badge.report none (probe s route z) t ↔
      ∃ i,t=Mealy.date i ∧ z≠both ∧ phases s.later≤i := by
  simp only [events,List.head?_eq_none_iff,emptyWord]

theorem forever (t : Nat) : ¬Badge.report none (probe s route both) t := by simp [normal]

theorem zeroWord (f : Route) (i : Nat) :
    ((book s f).source 0 i).tape=[] := by
  induction i with
  | zero => exact ((book s f).empty 0 0).mpr rfl
  | succ i ih => rw [Badge.Book.step];simp [CTS.next,ih]

theorem stop (k t : Nat) :
    Badge.report none (FiveRead.read (flipAt s route both k)) t ↔
      ∃ i,t=Mealy.date i ∧ phases s.later*k≤i := by
  rw [fullChange s route both k true (productive k) none t]
  apply exists_congr
  intro i
  by_cases a : i<phases s.later*k
  · rw [if_pos a,faithful]
    simp [List.head?_eq_none_iff,emptyWord,a,Nat.not_le_of_gt a]
  rw [if_neg a]
  change (_ ∧ ((book (refresh s k) route).source 0 _).tape.head?=none) ↔ _
  rw [zeroWord]
  simp [Nat.le_of_not_lt a]

theorem restored (z : Bits) (l : z≠both) (t : Nat) :
    ¬Badge.report none (FiveRead.read (flipAt s route z 1)) t := by
  have a : spin route z 1=holding false := (choose z 1).mpr ⟨l,by decide⟩
  rw [fullChange s route z 1 false a none t]
  rintro ⟨i,_,v⟩
  by_cases u : i<phases s.later*1
  · rw [if_pos u,faithful,List.head?_eq_none_iff] at v
    exact absurd ((emptyAt _ _ _).mp v).2 (by omega)
  rw [if_neg u,List.head?_eq_none_iff] at v
  change ((book (refresh s 1) route).source (pack both) _).tape=[] at v
  rw [faithful] at v
  exact ((emptyAt _ _ _).mp v).1 rfl

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Admission.Fresh.Renew
