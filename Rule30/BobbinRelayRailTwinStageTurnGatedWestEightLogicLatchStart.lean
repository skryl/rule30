import Rule30.BobbinRelayRailTwinStageTurnGatedWestEightLogicLatchInput

/-!
Start two turns earlier on the same periodic controller. Commands
3 and 6 load the product. Translating the physical row at tick 16
then gives the previously certified autonomous orbit exactly.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Logic.Trio.Latch
set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 32000000

def pre := Loop.boot (Loop.ring code) 14

theorem entered (w : Nat) (i : Int) :
    Rule30.run (pre w) 16 (i-2)=row (round w) i := by
  have a := Loop.invariant (Loop.ring code) 14 w 2
  have b := Loop.schedule code (round w) 0
  by_cases l : i<0
  · have x := a.1 (-1-i).toNat
    have y := b.1 (-1-i).toNat
    rw [show (0:Int)-↑(2:Nat)-1-↑(-1-i).toNat=i-2 by omega] at x
    rw [show (0:Int)-↑(0:Nat)-1-↑(-1-i).toNat=i by omega] at y
    exact x.trans y.symm
  have x := a.2 i.toNat
  have y := b.2.1 i.toNat
  rw [show (0:Int)-↑(2:Nat)+↑i.toNat=i-2 by omega] at x
  rw [show (0:Int)-↑(0:Nat)+↑i.toNat=i by omega] at y
  exact x.trans y.symm

theorem aligns (w t : Nat) (i : Int) :
    Rule30.run (pre w) (16+t) (i-2)=Rule30.run (row (round w)) t i := by
  induction t generalizing i with
  | zero => exact entered w i
  | succ t ih =>
    rw [←Nat.add_assoc,Rule30.run,Rule30.run,Rule30.step,Rule30.step,
      show i-2-1=i-1-2 by omega,show i-2+1=i+1-2 by omega,
      ih,ih,ih]

theorem entryProduct {x : Bool} {w : Nat} (h : (state x).Holds (round w)) :
    Rule30.run (pre w) 16 1=x := by
  have g := entered w 3
  exact g.trans ((field _ 0 3).trans (visible h))

theorem forever {x : Bool} {w : Nat} (h : (state x).Holds (round w)) (k : Nat) :
    let r := pre w
    let t := 16+128*k
    let p : Int := 1-16*↑k
    Rule30.run r (t+48) (p-9)=Rule30.run r t p ∧
    Rule30.run r (t+64) (p-6)=
      (!Rule30.run r t p && (Rule30.run r (t+48) (p-1) || Rule30.run r (t+48) (p+2))) ∧
    Rule30.run r (t+128) (p-16)=Rule30.run r (t+64) (p-6) := by
  have e : armed (round w) := by rw [armed,visible h];exact h
  have f := direct e k
  dsimp only at f ⊢
  rw [Nat.add_assoc,Nat.add_assoc,Nat.add_assoc,
      show (1:Int)-16*↑k-9=3-16*↑k-9-2 by omega,
      show (1:Int)-16*↑k-6=3-16*↑k-6-2 by omega,
      show (1:Int)-16*↑k-1=3-16*↑k-1-2 by omega,
      show (1:Int)-16*↑k+2=3-16*↑k+2-2 by omega,
      show (1:Int)-16*↑k-16=3-16*↑k-16-2 by omega,
      show (1:Int)-16*↑k=3-16*↑k-2 by omega]
  simp only [aligns]
  exact f

theorem signalsAt (w k : Nat) :
    let t := 16+(128*k+48)
    let p : Int := -8-16*↑k
    (Rule30.run (pre w) t p,Rule30.run (pre w) t (p+8),Rule30.run (pre w) t (p+11))=
      triple (sample (register (round w) k)) := by
  dsimp only
  rw [show (-8:Int)-16*↑k+8=0-↑(16*k+6:Nat)+↑(8:Nat)-2 by omega,
      show (-8:Int)-16*↑k+11=0-↑(16*k+6:Nat)+↑(11:Nat)-2 by omega,
      show (-8:Int)-16*↑k=0-↑(16*k+6:Nat)+↑(0:Nat)-2 by omega,
      show 128*k+48=8*(16*k+6) by omega,aligns,aligns,aligns]
  exact mirror (round w) k

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Logic.Trio.Latch
