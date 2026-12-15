import Rule30.TwoSixValveNativeNext

/-! The first two loaded digits, with the sentinel case included. -/
namespace Rule30.Two.Six.Valve.Native.Next

variable {x y : Nat} {c : Case}

theorem single (r : Prime.pack x y%36=residue c) :
    residue c=1 ↔ x=0 ∧ y=0 := by
  rw [←r]
  constructor
  · have u := Prime.testX x y
    have v := Prime.testY x y
    omega
  rintro ⟨rfl,rfl⟩
  decide

theorem counters (r : Prime.pack x y%36=residue c) :
    (residue c%3=0 ↔ 0<y) ∧ (residue c%9=0 ↔ 1<y) := by
  rw [←r]
  constructor
  · have := Prime.testY x y
    omega
  cases y with
  | zero => have := Prime.testY x 0;omega
  | succ y =>
    have := Prime.testY x y
    rw [Prime.incY]
    omega

theorem fields (r : Prime.pack x y%36=residue c) :
    ((input x y)[0]?.getD 7=residue c%6) ∧ ((input x y)[1]?.getD 7=second c) := by
  have l := width x y
  constructor
  · have h := congrFun (initial x y) 0
    rw [data,List.getElem?_eq_getElem (by omega),Option.getD_some,low] at h
    rw [List.getElem?_eq_getElem (by omega),Option.getD_some,h,←r]
    omega
  by_cases a : residue c=1
  · obtain ⟨rfl,rfl⟩ := (single r).mp a
    rw [second,if_pos a]
    rfl
  have u : ¬(x=0 ∧ y=0) := fun b => a ((single r).mpr b)
  have h := congrFun (initial x y) 1
  rw [data,List.getElem?_eq_getElem (by omega),Option.getD_some,digit,Nat.pow_one] at h
  rw [List.getElem?_eq_getElem (by omega),Option.getD_some,h,second,if_neg a,←r]
  omega

theorem encodes (r : Prime.pack x y%36=residue c) : key c<+:payload x y := by
  let u := [6]++input x y
  let z := List.ofFn (fun j : Fin (3*(u.length+1)) => (u[j.val/3]?.getD 7).testBit (j.val%3))
  let z₀ := List.ofFn (fun i : Fin 9 => ((letters c)[i.val/3]?.getD 7).testBit (i.val%3))
  have a (i : Nat) (l : i<3) : (letters c)[i]?.getD 7=u[i]?.getD 7 := by
    rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl
    · rfl
    · exact (fields r).1.symm
    exact (fields r).2.symm
  have m : z₀<+:z := by
    apply List.prefix_iff_eq_take.mpr
    have l : z₀.length=9 := List.length_ofFn
    rw [l]
    apply List.ext_getElem
    · rw [l,List.length_take_of_le (by simp [z,u,width];omega)]
    intro i b d
    simp only [List.getElem_take,z,z₀,List.getElem_ofFn,a (i/3) (by omega)]
  change Log.table program ++ z₀<+:Log.table program ++ z
  obtain ⟨v,t⟩ := m
  exact ⟨v,by rw [List.append_assoc,t]⟩

end Rule30.Two.Six.Valve.Native.Next
