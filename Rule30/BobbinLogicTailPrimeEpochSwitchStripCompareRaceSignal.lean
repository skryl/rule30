import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareRaceResult

/-! Even a lost race does not erase the
arriving data pin. Both writes at the beacon time still
depend on that one bit. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Timer.Launch.Age.Race

theorem payloadRay (a b : Nat) (n : Nat) :
    Loop.lead (Rule30.run (input a b false) n) (Rule30.run (input a b true) n)
      (site (arrivalB b)-1+↑n) := by
  apply Loop.carry
  rw [input,input,payload,payload]
  generalize mask (arrivalB b)=m
  cases m
  · exact dataRay _ _
  have h := dataRay (prepared a) (arrivalB b)
  exact ⟨Ne.symm h.1,fun i g => (h.2 i g).symm⟩

theorem subsequent (a b : Nat) :
    let x := input a b false
    let y := input a b true
    let t := arrivalB b
    target x t≠target y t ∧ firstWrite x t≠firstWrite y t ∧
      secondWrite x t≠secondWrite y t := by
  dsimp only
  have u := (payloadRay a b (arrivalB b)).1
  have v := (payloadRay a b (arrivalB b+1)).1
  have w := (payloadRay a b (arrivalB b+2)).1
  rw [site,show (-3:Int)-2*↑(arrivalB b)-1+↑(arrivalB b)=
    -2-↑(arrivalB b)+ -2 by omega] at u
  rw [site,show (-3:Int)-2*↑(arrivalB b)-1+↑(arrivalB b+1:Nat)=
    -2-↑(arrivalB b+1:Nat)+0 by omega] at v
  rw [site,show (-3:Int)-2*↑(arrivalB b)-1+↑(arrivalB b+2:Nat)=
    -2-↑(arrivalB b+2:Nat)+2 by omega] at w
  exact ⟨u,v,w⟩

theorem separated (a b : Nat) (l : a≤b) :
    let x := input a b false
    let y := input a b true
    let u := arrivalA a
    let v := arrivalB b
    u<v ∧ secondWrite x u=secondWrite y u ∧ secondWrite x v≠secondWrite y v := by
  dsimp only
  have h := earlier a b l
  have f (p : Bool) : secondWrite (input a b p) (arrivalA a)=(!generated a) := by
    have g := (selection a b p).2
    rw [tick,Nat.min_eq_left (Nat.le_of_lt h),if_neg (Nat.not_lt.mpr l)] at g
    exact g
  exact ⟨h,(f false).trans (f true).symm,(subsequent a b).2.2⟩

end Rule30.WriteChain.Strip.Head.Train.Compare.Timer.Launch.Age.Race
