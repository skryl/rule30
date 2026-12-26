import Rule30.CouplerStripeSelectBankVoteEastRulerProgramDriveReturnSpineSwitchRelayPeriod
import Rule30.CouplerStripeSelectBankVoteEastRulerProgramDriveReturnSpineSwitchRelayDualRun

/-! Two consecutive launches with opposite inputs read
the same two table entries. The pair of launches repeats
indefinitely. Every additional western cell is free. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Return.Selector.Relay.Dual
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
open Switch.Register (right Shared Cycle)
attribute [local irreducible] cell Switch.Register.right


variable {x : Row} {u v : Table} {s : Bool} {t : Nat}

theorem header (u v : Table) :
    code u v >>> 9=bits false false false true false ⟨false,false⟩ ∧
    code u v >>> 6=long false false false false false true := by
  rcases u with ⟨a,b⟩
  rcases v with ⟨c,d⟩
  decide +revert +kernel

theorem fixed (h : Suffix x 0 (-44) (code u v)) :
    Suffix x 0 (-35) (bits false false false true false ⟨false,false⟩) := by
  intro k
  rw [←(header u v).1,Nat.testBit_shiftRight,
    show (-35:Int)+↑k= -44+↑(9+k:Nat) by omega,h]

theorem high (h : Suffix x 0 (-44) (code u v)) : Flow.Beacon x 0 :=
  Holds.beacon (show Holds _ false false false true false from trim (fixed h))

theorem loop (h : Suffix x 0 (-44) (code u v)) : Cycle x (-44) 1048576 := by
  have f := fixed h
  have a := Machine.live f 8
  rw [show (8:Nat)=0+8 by rfl,Machine.eight f 0] at a
  have y := Machine.live f 0
  have w : Cycle x (-38) 65536 := by
    intro i l
    have e := a (i+38).toNat
    rw [←y,show (-38:Int)+↑(i+38).toNat=i by omega,
      show (8192*(0+8):Nat)=65536 by decide,Nat.mul_zero,same,start] at e
    exact e
  rw [show (-44:Int)= -38-3*↑(2:Nat) by decide]
  exact w.blocks (by decide) 2

theorem pairs (h : Suffix x 0 (-44) (code u v)) (m : Nat) :
    Visit x (1048576*m+988) u v true ∧ Visit x (1048576*m+9180) u v false := by
  have g : Suffix x (1048576*m) (-44) (code u v) := by
    intro k
    rw [same,(loop h).times m _ (by omega),←start x,h]
  have y := g.after 988
  obtain ⟨a,b⟩ := checked u v
  refine ⟨actual y a (high h),?_⟩
  rw [show 1048576*m+9180=1048576*m+988+8192 by omega]
  exact actual (y.after 8192) b (high h)

theorem Visit.next (h : Suffix x 0 (-44) (code u v)) (a : Visit x t u v s) :
    output x 0 (-38) t 3=applyBit (entry x 0 (-38) t 2)
      (applyBit v (applyBit u s)) := by
  rw [handoff (high h) (by decide) t 2,a.done]

theorem Visit.physical (a : Visit x t u v s) :
    let z := date x 0 (-38) t 2
    Rule30.run x (t+3) (-41+↑(t+3:Nat))=applyBit u s ∧
      Rule30.run x z (-44+↑z)=applyBit v (applyBit u s) := by
  have p := a.read
  have q := a.done
  simp only [output,state,port,show site (-38) 1= -41 by decide,
    show site (-38) 2= -44 by decide,a.stamp,right] at p q
  exact ⟨p,q⟩

theorem program (u v : Table) :
    let x := row u v
    (∀i : Int,i< -44 → x i=false) ∧ (∀i : Int,0<i → x i=false) ∧
    ∀m,Visit x (1048576*m+988) u v true ∧ Visit x (1048576*m+9180) u v false := by
  have h : Suffix (row u v) 0 (-44) (code u v) := Drive.load _ _ _
  have y : Holds (row u v) false false false true false := trim (fixed h)
  exact ⟨fun _ l => if_pos l,fun _ l => (pins y).east _ (by omega),pairs h⟩

end Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Return.Selector.Relay.Dual
