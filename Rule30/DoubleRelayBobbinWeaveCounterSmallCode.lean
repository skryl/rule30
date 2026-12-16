import Rule30.DoubleRelayBobbinWeaveCounterSmall

/-! An exact 312-entry alphabet per instruction. The first/middle
flags take three values, the two pointer flags take four, and the
phase with its temporary storage takes 26. -/
namespace Rule30.DoubleRelay.Bobbin.Weave.Counter.Small
set_option Elab.async false
set_option maxHeartbeats 3000000
variable {n : Nat}

def index (s : Letter (Fin n)) : Fin (312*n) :=
  ⟨312*s.pc.val + 104*s.place.val + 52*s.x.toNat + 26*s.y.toNat + s.aux.val,by
     have a : s.x.toNat<2 := by cases s.x <;> decide
     have b : s.y.toNat<2 := by cases s.y <;> decide
     omega⟩

def letter (i : Fin (312*n)) : Letter (Fin n) :=
  ⟨⟨i.val/312,by omega⟩,decide (i.val/52%2=1),decide (i.val/26%2=1),
    ⟨i.val/104%3,by omega⟩,⟨i.val%26,by omega⟩⟩

theorem letter_index (s : Letter (Fin n)) : letter (index s)=s := by
  rcases s with ⟨p,x,y,j,t⟩
  cases x <;> cases y <;> simp only [index,letter,Bool.toNat_true,Bool.toNat_false,
    Letter.mk.injEq,Fin.ext_iff,decide_eq_true_eq,decide_eq_false_iff_not] <;> omega

theorem index_letter (i : Fin (312*n)) : index (letter i)=i := by
  apply Fin.ext
  by_cases u : i.val/52%2=1 <;> by_cases v : i.val/26%2=1 <;>
    simp [letter,index,u,v] <;> omega

def symbols (n : Nat) : Track.Alphabet (Letter (Fin n)) where
  n := 312*n
  id v := (index v).val
  bound v := (index v).isLt
  inj x y h := by
    have e : index x=index y := Fin.ext h
    rw [←letter_index x,e,letter_index]
  all := List.ofFn letter
  complete v := List.mem_ofFn.mpr ⟨index v,letter_index v⟩

theorem full (n : Nat) :
    (symbols n).n=312*n ∧ (symbols n).all.length=312*n ∧ (symbols n).all.Nodup := by
  refine ⟨rfl,List.length_ofFn,?_⟩
  apply List.pairwise_iff_getElem.mpr
  intro i j a b d
  simp only [symbols,List.getElem_ofFn,ne_eq]
  intro e
  have h := congrArg index e
  rw [index_letter,index_letter] at h
  exact (Nat.ne_of_lt d) (congrArg Fin.val h)

end Rule30.DoubleRelay.Bobbin.Weave.Counter.Small
