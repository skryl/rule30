import Rule30.BobbinRelayRailTwinStageTurnGatedWestEightLogicFour

/-!
Two returned contacts and a newly admitted fourth operand.
The first NAND selects a branch in round two. The round-two
contact again matters in round three. Its value zero forces
a high, independently of the fourth operand.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Logic.Return.Four
open Plan.Packed
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 24000000

def round (z : Nat) := result (back z)

theorem nextRound (w k : Nat) : tape w (6*(k+1)+4)=round (tape w (6*k+4)) := by
  rw [(before w (k+1)).2.2,next]
  rfl

theorem second (w : Nat) : tape w 10=round (result w) := by
  rw [←context]
  exact nextRound w 0

theorem later (w : Nat) : tape w 16=round (tape w 10) := nextRound w 1

theorem portLow {n x y : Nat} (a : Bool) (h : SameLow n x y) :
    SameLow n (port x a) (port y a) := by
  intro i l
  by_cases k : i<1
  · rw [port,port,fixPrefix _ _ _ i k,fixPrefix _ _ _ i k]
  rw [port,port,suffix _ _ _ _ (by omega),suffix _ _ _ _ (by omega),
    Nat.testBit_shiftRight,Nat.testBit_shiftRight]
  exact h _ (by omega)

theorem startLow (c d e f : Bool) (v : Nat) :
    SameLow 35 (tape (input c d e f v) 4) (result (raw c d e f)) ∧
    SameLow 43 (tape (input c d e f v) 10) (round (result (raw c d e f))) := by
  rw [←context (raw c d e f)]
  have h := localTape 10 (n:=43) (fixPrefix 113 (raw c d e f) v)
  rw [second (raw c d e f),←context (raw c d e f)] at h
  exact ⟨localTape 4 (fun j l => fixPrefix _ _ _ j (by omega)),h⟩

theorem roundLow {x y : Nat} (h : SameLow 43 x y) :
    SameLow 1 (round x) (round y) :=
  stepLocal six (stepLocal six (stepLocal four (stepLocal three
    (stepLocal Clock.five (stepLocal three h)))))

theorem firstKernel : ∀c d e f a,
    let z := result (raw c d e f)
    let w := again (port z a)
    w.testBit 0=(!a) ∧ w.testBit 6=(!a) ∧ w.testBit 4=(!a && c && d && !e) := by
  decide +kernel

theorem lastKernel : ∀c d e f a,
    let z := round (result (raw c d e f))
    (round (port z a)).testBit 0=(!a || (c && d && e && !f)) := by
  decide +kernel

theorem kernels (c d e f a : Bool) (v : Nat) :
    let w := input c d e f v
    let x := again (port (tape w 4) a)
    x.testBit 0=(!a) ∧ x.testBit 6=(!a) ∧ x.testBit 4=(!a && c && d && !e) ∧
    (round (port (tape w 10) a)).testBit 0=(!a || (c && d && e && !f)) := by
  obtain ⟨p,q⟩ := startLow c d e f v
  have r : SameLow 7 (again (port (tape (input c d e f v) 4) a))
      (again (port (result (raw c d e f)) a)) :=
    stepLocal four (stepLocal three (stepLocal Clock.five (stepLocal three (portLow a p))))
  obtain ⟨i,j,k⟩ := firstKernel c d e f a
  exact ⟨(r 0 (by decide)).trans i,(r 6 (by decide)).trans j,(r 4 (by decide)).trans k,
    (roundLow (portLow a q) 0 (by decide)).trans (lastKernel c d e f a)⟩

theorem line : ∀c d e f,
    let z := result (raw c d e f)
    let t := round z
    z.testBit 0=nand c d ∧ t.testBit 0=(c && d && e) ∧
    (again t).testBit 6=(c && d && e) ∧
    (pairTwo c d e).testBit 0=(!(c && d && e)) ∧
    (pairThree c d e f).testBit 2=(!(c && d && e)) := by
  decide +kernel

theorem cascade (c d e f : Bool) (v : Nat) :
    let w := input c d e f v
    pin w 4 0=nand c d ∧ pin w 8 6=(!pin w 4 0) ∧
    pin w 9 0=(!(c && d && e)) ∧ pin w 10 0=(c && d && e) ∧
    pin w 14 6=pin w 10 0 ∧ pin w 15 2=(!pin w 10 0) ∧
    pin w 16 0=(!(c && d && e && f)) := by
  let w := input c d e f v
  obtain ⟨p,q⟩ := startLow c d e f v
  obtain ⟨a,b,g,h,i⟩ := line c d e f
  have y : pin w 10 0=(c && d && e) := (field w 10 0).trans ((q 0 (by decide)).trans b)
  have r : pin w 8 6=(!pin w 4 0) := by
    have s := (kernels c d e f ((tape w 4).testBit 0) v).2.1
    change (again (port (tape w 4) ((tape w 4).testBit 0))).testBit 6=_ at s
    rw [unchanged] at s
    have j : tape w 8=again (tape w 4) := incoming w 0
    rw [field,j,field]
    exact s
  have m : pin w 14 6=pin w 10 0 := by
    have t : SameLow 15 (again (tape w 10)) (again (round (result (raw c d e f)))) :=
      stepLocal four (stepLocal three (stepLocal Clock.five (stepLocal three q)))
    have j : tape w 14=again (tape w 10) := incoming w 1
    rw [y,field,j,t 6 (by decide)]
    exact g
  have z : pin w 16 0=(!(c && d && e && f)) := by
    have k := (kernels c d e f ((tape w 10).testBit 0) v).2.2.2
    change (round (port (tape w 10) ((tape w 10).testBit 0))).testBit 0=_ at k
    rw [unchanged] at k
    rw [field,later,k,←field,y]
    cases c <;> cases d <;> cases e <;> cases f <;> rfl
  refine ⟨(field w 4 0).trans ((p 0 (by decide)).trans a),r,
    ((ports c d e f v 0 (by decide)).2.1).trans h,y,m,?_,z⟩
  exact ((ports c d e f v 2 (by decide)).2.2).trans (i.trans (congrArg Bool.not y.symm))

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Logic.Return.Four
