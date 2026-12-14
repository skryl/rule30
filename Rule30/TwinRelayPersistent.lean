import Rule30.TwinRelayOperands
import Rule30.TwinRelayEncoding

/-!
One independently chosen operand has an effect without a horizon.
For any stage k, compare the all-one NAND stream against a single
zero in the operand slot of stage k. The same stock works for all k.
-/
namespace Rule30.Twin.Loop
open RingScan

def exceptAt (k : Nat) := nandScript (replace white k false)

theorem common_left :
    ∃ b r,0<r ∧ Repeats (input (nandScript white) false) b r ∧
    ∀ k v,∀ i>address k+4+6*k,
      input (exceptAt k) v i=input (nandScript white) false i := by
  obtain ⟨b,r,h,_,a⟩ := periodic (nandScript white) 1 (by decide) rfl
  refine ⟨9+b,r,h,?_,?_⟩
  · intro i hi
    simp only [input,if_neg (show ¬i+r<5 by omega),if_neg (show ¬i<5 by omega),
      if_neg (show ¬i+r<9 by omega),if_neg (show ¬i<9 by omega)]
    rw [show i+r-9=i-9+r by omega,a _ (by omega)]
  intro k v i hi
  rw [exceptAt,cell_extent _ _ _ _ _ (.inr hi),same_input _ false v,replace,
    if_neg (by unfold address at hi;omega)]

theorem distinct_start (k : Nat) :
    view (nandScript white) false k (address k)≠view (nandScript white) true k (address k) := by
  induction k with
  | zero =>
    rw [command_bit,command_bit,eval,eval]
    decide
  | succ k ih => rw [always_true,always_true];exact fun h => ih (Bool.not_inj h)

theorem phase (k : Nat) : ∃ v,view (nandScript white) v k (address k)=false := by
  have a := distinct_start k
  cases u : view (nandScript white) false k (address k)
  · exact ⟨false,u⟩
  cases r : view (nandScript white) true k (address k)
  · exact ⟨true,r⟩
  exact False.elim (a (u.trans r.symm))

theorem other_phase (k j : Nat) (v : Bool) (h : k≠j) :
    view (exceptAt k) v (j+1) (address (j+1))=
      (!view (exceptAt k) v j (address j)) := by
  obtain ⟨a,b,c⟩ := nand_actual (replace white k false) v j
  unfold exceptAt
  rw [c,b,a,replace,if_neg (Ne.symm h),white,nand]
  simp

theorem persistent (k : Nat) :
    ∃ v,
    (∀ i<span (3*k),view (exceptAt k) v k i=
      replace (view (nandScript white) v k) (address k+4) false i) ∧
    view (nandScript white) v k (address k+4)=true ∧
    ∀ j>k,view (nandScript white) v j (address j)≠view (exceptAt k) v j (address j) := by
  obtain ⟨v,h⟩ := phase k
  refine ⟨v,fun _ l => one_operand white k false v _ l,(nand_actual white v k).1,?_⟩
  intro j a
  obtain ⟨r,e⟩ := Nat.exists_eq_add_of_le (show k+1≤j by omega)
  subst j
  clear a
  induction r with
  | zero =>
    rw [Nat.add_zero,always_true,h]
    obtain ⟨u,b,c⟩ := nand_actual (replace white k false) v k
    unfold exceptAt
    rw [c,b,u,replace,if_pos rfl,nand]
    simp
  | succ r ih =>
    rw [← Nat.add_assoc,always_true,other_phase _ _ _ (by omega)]
    exact fun e => ih (Bool.not_inj e)

theorem later_writes (k : Nat) :
    ∃ v, ∀ j>k,
    view (nandScript white) v (j+1) (address j+11)≠
      view (exceptAt k) v (j+1) (address j+11) := by
  obtain ⟨v,_,_,h⟩ := persistent k
  refine ⟨v,?_⟩
  intro j a
  have q := h j a
  rw [command_bit,command_bit] at q
  rw [(written _ _ _).2.1,(written _ _ _).2.1]
  have u : (exceptAt k) j=nandScript white j := by
    rw [exceptAt,nandScript,nandScript,replace,if_neg (by omega)]
  rw [u]
  cases l : eval (nandScript white) v j <;> cases r : eval (exceptAt k) v j <;>
    rw [l,r] at q <;> first | exact False.elim (q rfl) | exact changes _ | exact Ne.symm (changes _)

end Rule30.Twin.Loop
