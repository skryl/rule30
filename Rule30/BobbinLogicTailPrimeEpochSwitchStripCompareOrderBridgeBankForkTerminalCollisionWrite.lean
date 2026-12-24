import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalCollisionScan

/-! Transfer two independent literal inputs to the distant AND.
The first step mixes its stored output with A. One step later
B selects either restoration of the AND or replacement by A. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Collision
open Carrier (ray)

variable {a b c d : Bool} {x : Row}

theorem data (g : load x a b c d) (t : Nat) (l : t<60488) :
    channel x t 0=atTick (top a) t ∧ channel x t 1=atTick (stream 1) t := by
  rw [topBit _ _ l,resolve _ _ (by decide) l,resolve _ _ (by decide) l]
  have f : channel x t 1=channel (background c d) t 1 :=
    shadow g t _ (by omega) (by unfold front;omega)
  exact ⟨(leading g _ (by omega)).trans (congrArg (fun z => a ^^ z)
    (fields c d _ 0 l (by decide))),f.trans (fields c d _ 1 l (by decide))⟩

theorem observed (g : load x a b c d) (t : Nat) (l : t≤60488) :
    channel x t (-1)=atTick (one a b) t ∧ channel x t (-2)=atTick (two a b) t := by
  have f := recorded a b
  simp only [verifies,Bool.and_eq_true] at f
  obtain ⟨⟨⟨p,q⟩,_⟩,_⟩ := f
  induction t with
  | zero =>
    obtain ⟨k,m⟩ := start g
    exact ⟨k.trans (begins p).symm,m.trans (begins q).symm⟩
  | succ t ih =>
    obtain ⟨u,v⟩ := ih (by omega)
    obtain ⟨i,j⟩ := data g t l
    rw [emit,emit x t (-2),evolves p _ l,evolves q _ l,orBit,orBit]
    simp only [show (-1:Int)+1=0 by decide,show (-1:Int)+2=1 by decide,
      show (-2:Int)+1= -1 by decide,show (-2:Int)+2=0 by decide,u,v,i,j,and_self]

theorem actions (g : load x a b c d) :
    ray x 60488 603581=(a ^^ b) ∧ ray x 60488 603582=b := by
  have f := recorded a b
  simp only [verifies,Bool.and_eq_true,beq_iff_eq] at f
  obtain ⟨u,v⟩ := observed g 60488 (by decide)
  exact ⟨v.trans f.2,u.trans f.1.2⟩

theorem mix (g : load x a b c d) :
    ray x 60488 603583=(a ^^ ray x 8 603583) := by
  obtain ⟨u,v,w⟩ := about g
  change ray x (60487+1) 603583=_
  rw [Carrier.advance,show (603583:Int)-2=603581 by decide,
    show (603583:Int)-1=603582 by decide,u,v,w]
  exact (show ∀r s : Bool,localRule (!r) false (!s)=(r ^^ s) by decide) _ _

theorem store (g : load x a b c d) :
    ray x 60489 603583=(if b then a else ray x 8 603583) := by
  obtain ⟨u,v⟩ := actions g
  change ray x (60488+1) 603583=_
  rw [Carrier.advance,show (603583:Int)-2=603581 by decide,
    show (603583:Int)-1=603582 by decide,u,v,mix g]
  exact (show ∀a b s : Bool,localRule (a ^^ b) b (a ^^ s)=(if b then a else s)
    by decide) _ _ _

theorem direct (a b c d : Bool) :
    let x := input a b c d
    ray x 8 603583=(c && d) ∧ ray x 60488 603583=(a ^^ (c && d)) ∧
    ray x 60489 603583=(if b then a else c && d) := by
  have g : load (input a b c d) a b c d := fun _ _ _ => rfl
  dsimp only
  rw [mix g,store g,computed g]
  exact ⟨rfl,rfl,rfl⟩

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Collision
