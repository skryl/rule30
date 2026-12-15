import Rule30.QuickStopFreeFreshEdit

/-! Initialize just two cells. The eastern signal and the change at
site 26 cooperate after 114 genuine missed trials, even though the
immediate decision ignores the change. The other three rows stay
in rhythm forever. Nothing is written after initialization. -/
namespace Rule30.Quick.Stop.Free.Port.Fresh

def data (b : Bool) := raw seed 28 ^^^ (if b then 2^252 else 0)
def board (a b : Bool) := if a then toggle (seedRow (data b)) else seedRow (data b)

set_option maxRecDepth 10000
set_option maxHeartbeats 30000000

private theorem certified :
    (∀ b : Bool,data b%2^20=0xa5a8e ∧ data b%2^35=(state false).get 17 ∧
      (data b).testBit 25=true ∧ (data b).testBit 252=b) ∧
    (clear (data false ^^^ 2^25) 84=true ∧
      raw (data false ^^^ 2^25) 84%2^35=(state false).get 21) ∧
    (clear (data true ^^^ 2^25) 114=true ∧
      sample (raw (data true ^^^ 2^25) 114)=125) := by
  decide +kernel

theorem input (a b : Bool) : board a b 26=(!a) ∧ board a b 253=b := by
  obtain ⟨_,_,h,g⟩ := certified.1 b
  have u : seedRow (data b) 26=true := ((east _ 26) 25 (by decide)).trans h
  have v : seedRow (data b) 253=b := ((east _ 253) 252 (by decide)).trans g
  cases a <;> simp [board,toggle,u,v]

theorem common (a b : Bool) (i : Int) (c : i≠26) (d : i≠253) :
    board a b i=board false false i := by
  have h : board a b i=seedRow (data b) i := by cases a <;> simp [board,toggle,c]
  rw [h]
  change _=seedRow (data false) i
  by_cases g : i≤0
  · obtain ⟨j,rfl⟩ : ∃ j : Nat,i= -↑j := ⟨(-i).toNat,by omega⟩
    rw [seedRow,seedRow,Decade.west,Decade.west]
  obtain ⟨j,rfl⟩ : ∃ j : Nat,i=1+↑j := ⟨(i-1).toNat,by omega⟩
  cases b
  · rfl
  simp only [seedRow,Decade.east,data,if_true,if_false,Nat.testBit_xor,Nat.testBit_two_pow,
    decide_eq_false (show 252≠j by omega)]
  simp

theorem negative (a b : Bool) (h : (a && b)=false) : Silent (board a b) := by
  have v := Port.init (certified.1 b).1
  cases a with
  | false =>
    exact (v.neutral (i:=⟨17,by decide⟩) (east _ _) (certified.1 b).2.1).running
  | true =>
    change b=false at h
    subst b
    exact silence (primed v) (upper (east _ _)) certified.2.1.1 (i:=⟨21,by decide⟩)
      certified.2.1.2

theorem positive : Trigger (board true true) 114 :=
  trigger (primed (Port.init (certified.1 true).1)) (upper (east _ _)) certified.2.2.1
    certified.2.2.2

theorem gate (a b : Bool) (t : Nat) :
    reports (board a b) t ↔ a=true ∧ b=true ∧ t=1286 := by
  by_cases u : (a && b)=true
  · obtain ⟨rfl,rfl⟩ := Bool.and_eq_true_iff.mp u
    simpa using positive.2.2.1 t
  have s := (negative _ _ (Bool.eq_false_iff.mpr u)).2
  constructor
  · intro v
    have m : Primed (board a b) := by
      have y := Port.init (certified.1 b).1
      cases a
      · exact y
      exact primed y
    obtain ⟨j,r,_⟩ := (m.exact.2.2.2 t).mp v
    exact False.elim (Bool.false_ne_true ((s j).symm.trans r.1))
  rintro ⟨h,g,_⟩
  exact False.elim (u (Bool.and_eq_true_iff.mpr ⟨h,g⟩))

end Rule30.Quick.Stop.Free.Port.Fresh
