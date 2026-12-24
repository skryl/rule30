import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalCollisionWrite

/-! Two more literal bits immediately west of the data packet
select the next operation on the actual result of the write.
The triangular correction at the guard is absorbed by that result. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Collision
open Carrier (ray)
set_option maxHeartbeats 15000000
set_option maxRecDepth 4000

def three (a b e : Bool) := integrate e (two a b ||| one a b)

def four (a b e f : Bool) := integrate f (three a b e ||| two a b)

def passed (a b e f : Bool) :=
  valid (three a b e) (two a b ||| one a b) e &&
  valid (four a b e f) (three a b e ||| two a b) f &&
  (atTick (three a b e) 60488 == (e ^^ a ^^ b)) &&
  ((atTick (four a b e f) 60488 ^^ ((e ^^ a ^^ b) || (a ^^ b))) == (f ^^ b))

theorem check : ∀a b e f : Bool,passed a b e f=true := by decide +kernel

structure Packet (x : Row) (a b c d e f : Bool) : Prop where
  core : load x a b c d
  mode : x 482604=e
  operand : x 482603=f

variable {x : Row} {a b c d e f : Bool}

theorem received (g : Packet x a b c d e f) (t : Nat) (l : t≤60488) :
    channel x t (-3)=atTick (three a b e) t ∧
    channel x t (-4)=atTick (four a b e f) t := by
  have z := check a b e f
  simp only [passed,Bool.and_eq_true] at z
  obtain ⟨⟨⟨p,q⟩,_⟩,_⟩ := z
  induction t with
  | zero => exact ⟨g.mode.trans (begins p).symm,g.operand.trans (begins q).symm⟩
  | succ t ih =>
    obtain ⟨u,v⟩ := ih (by omega)
    obtain ⟨i,j⟩ := observed g.core t (by omega)
    rw [emit,emit x t (-4),evolves p _ l,evolves q _ l,orBit,orBit]
    simp only [show (-3:Int)+1= -2 by decide,show (-3:Int)+2= -1 by decide,
      show (-4:Int)+1= -3 by decide,show (-4:Int)+2= -2 by decide,u,v,i,j,and_self]

theorem arriving (g : Packet x a b c d e f) :
    ray x 60489 603581=(f ^^ b) ∧ ray x 60489 603582=(e ^^ (a && b)) := by
  obtain ⟨u,v⟩ := received g 60488 (by decide)
  have z := check a b e f
  simp only [passed,Bool.and_eq_true,beq_iff_eq] at z
  have p : ray x 60488 603579=atTick (four a b e f) 60488 := v
  have q : ray x 60488 603580=(e ^^ a ^^ b) := u.trans z.1.2
  obtain ⟨m,n⟩ := actions g.core
  change ray x (60488+1) 603581=_ ∧ ray x (60488+1) 603582=_
  rw [Carrier.advance x 60488 603581,Carrier.advance x 60488 603582,
    show (603581:Int)-2=603579 by decide,show (603581:Int)-1=603580 by decide,
    show (603582:Int)-2=603580 by decide,show (603582:Int)-1=603581 by decide,p,q,m,n]
  exact ⟨z.2,(show ∀a b e : Bool,localRule (e ^^ a ^^ b) (a ^^ b) b=(e ^^ (a && b))
    by decide) _ _ _⟩

theorem reuse (g : Packet x a b c d e f) :
    ray x 60490 603583=((f ^^ b) ^^ (e || ray x 60489 603583)) := by
  obtain ⟨m,n⟩ := arriving g
  change ray x (60489+1) 603583=_
  rw [Carrier.advance,show (603583:Int)-2=603581 by decide,
    show (603583:Int)-1=603582 by decide,m,n,store g.core]
  exact (show ∀a b e f q : Bool,localRule (f ^^ b) (e ^^ (a && b)) (if b then a else q)=
    ((f ^^ b) ^^ (e || (if b then a else q))) by decide) _ _ _ _ _

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Collision
