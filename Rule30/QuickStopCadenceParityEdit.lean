import Rule30.QuickStopCadenceParityResult

/-! On a separate copy flip the generated head bit at tick 50. The entire forward row rejoins the neutral class at tick 55. -/
namespace Rule30.Quick.Stop.Free.Port.Cadence.Parity

open Independent (Entire)

def original := board true true
def edited := Triplet.flip (run original 50) 27
def orbit (t : Nat) := if t<50 then run original t else run edited (t-50)
def seed44 := advance (advance (advance (advance (bits true true))))
def push : Nat → Nat
  | 0 => forward seed44 6 ^^^ 2^26
  | n+1 => Watched.tick ((0x7c3:Nat).testBit (6+n)) (push n)

theorem single (i : Int) : edited i≠run original 50 i ↔ i=27 :=
  Triplet.unique _ _ _

theorem at44 : run original 44=seedRow seed44 := by
  rw [original,board,show 44=11+(11+(11+11)) by decide,run_add,
    Triplet.replay (by decide +kernel),run_add,Triplet.replay (by decide +kernel),
    run_add,Triplet.replay (by decide +kernel),Triplet.replay (by decide +kernel)]
  rfl

theorem high : Primed (seedRow seed44) := Port.init (by decide +kernel)

theorem shielding {t : Nat} {j : Int} (l : j+↑t<27) :
    run edited t j=run (seedRow seed44) (6+t) j := by
  rw [←at44,←run_add,←Nat.add_assoc,show 44+6=50 by decide,run_add]
  apply light_cone
  intro i _ v
  rw [edited,Triplet.flip,if_neg (by omega)]

theorem replay (t : Nat) (l : t≤5) : Entire (run edited t) (push t) := by
  induction t with
  | zero =>
    have g : Entire (seedRow seed44) seed44 := fun j => east _ (j+1) j (by omega)
    have y := g.path high (by decide : 6≤11)
    intro i
    rw [run,edited,show 50=44+6 by decide,run_add,at44,Triplet.flip,push,y,
      Nat.testBit_xor,Nat.testBit_two_pow]
    by_cases v : i=26
    · subst i
      simp
    rw [if_neg (by omega),decide_eq_false (by omega),Bool.xor_false]
  | succ t ih =>
    have h := (ih (by omega)).step
    rw [shielding (by omega),high.clock (by omega)] at h
    exact h

theorem restored : run edited 5=seedRow (push 5) := by
  funext i
  by_cases l : i≤0
  · obtain ⟨j,rfl⟩ : ∃ j : Nat,i= -↑j := ⟨(-i).toNat,by omega⟩
    rw [shielding (by omega),show 6+5=11 by decide,
      (high.armed.reset high.wait).1,seedRow,Decade.west]
  obtain ⟨j,rfl⟩ : ∃ j : Nat,i=1+↑j := ⟨(i-1).toNat,by omega⟩
  rw [replay 5 (by decide),seedRow,Decade.east]

theorem rejoin : Neutral (run edited 5) := by
  rw [restored]
  have a : Primed (seedRow (push 5)) := Port.init (by decide +kernel)
  exact a.neutral (east _ 35) (i:=⟨22,by decide⟩) (by decide +kernel)

theorem continuousEdit (t : Nat) : orbit t 3=idle t := by
  rw [orbit]
  split
  · exact (termination true).1 t (by change t<153;omega)
  by_cases h : t<55
  · rw [shielding (by omega),←at44,←run_add,show 44+(6+(t-50))=t by omega]
    exact (termination true).1 t (by change t<153;omega)
  have v := rejoin.running.1 (t-55)
  rw [←run_add,show 5+(t-55)=t-50 by omega,idle,show (t-55)%11=t%11 by omega] at v
  exact v

end Rule30.Quick.Stop.Free.Port.Cadence.Parity
