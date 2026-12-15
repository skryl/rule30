import Rule30.QuickStopFreeWaveExact

/-! One initial bit preserves both first issue and
first site-3 loss dates, but exchanges the two surviving
operands, the site-20 bit, and the result of the edit. -/
namespace Rule30.Quick.Stop.Free.Port.Map.Wave

theorem one : Rotor.Front.Pair.Compass.Queue.Flare.Copy.flip (row 895 0) 28=row 1023 0 := by
  funext j
  rw [Rotor.Front.Pair.Compass.Queue.Flare.Copy.flip]
  by_cases m : j≤0
  · obtain ⟨i,rfl⟩ : ∃ i : Nat,j= -↑i := ⟨(-j).toNat,by omega⟩
    rw [if_neg (by omega),(member _ _).1.1,(member _ _).1.1]
  obtain ⟨i,rfl⟩ : ∃ i : Nat,j=1+↑i := ⟨(j-1).toNat,by omega⟩
  rw [row,row,seedRow,seedRow,Decade.east,Decade.east,
    show fill 1023 0=fill 895 0 ^^^ 2^27 by decide,Nat.testBit_xor,Nat.testBit_two_pow]
  by_cases h : i=27
  · subst i
    rw [if_pos (by decide),decide_eq_true rfl,Bool.xor_true]
  rw [if_neg (by omega),decide_eq_false (by omega),Bool.xor_false]

def Case (i u : Nat) (b : Bool) (d : Nat) :=
  let x := row i 0
  First (issued x) 4 ∧ value x 4=u ∧ First (Lead.signal x) 49 ∧
  run x 53 20=b ∧ Loss x 76 ∧ Ten.Break (Ten.trace x 4) d

theorem pair : Case 895 39 false 120 ∧ Case 1023 125 true 98 := by
  constructor
  · obtain ⟨a,u⟩ := produceHot (i:=895) (k:=4) (u:=39)
        (by decide +kernel) (by decide +kernel) (by decide)
    obtain ⟨w,l,h⟩ := report (member _ _).1 a (by decide)
    rcases h with ⟨_,v,g⟩|⟨e,_⟩
    · exact ⟨a,u,w,v,l,g⟩
    omega
  obtain ⟨a,u⟩ := produceHot (i:=1023) (k:=4) (u:=125)
      (by decide +kernel) (by decide +kernel) (by decide)
  obtain ⟨w,l,h⟩ := report (member _ _).1 a (by decide)
  rcases h with ⟨e,_⟩|⟨_,v,g⟩
  · omega
  exact ⟨a,u,w,v,l,g⟩

end Rule30.Quick.Stop.Free.Port.Map.Wave
