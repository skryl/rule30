import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveResult

/-! Embed the earlier two-gate rewrite between a fixed cyclic
source and any eastern data. The initial hold ensures that
a large interval on the western side is exactly the reference,
including the two remote literal pins. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge
open Carrier (ray Agree)

def bottom : Int := 58273-2*↑span

theorem inverse (x : Row) (k t : Nat) :
    (iter (port x) k t).2=ray x t (58272-↑k) := by
  induction k using Nat.strongRecOn generalizing t with
  | ind k ih =>
    rcases k with _|_|k
    · rfl
    · rfl
    change localRule (iter (port x) k (t+1)).2 (iter (port x) (k+1) t).2
      (iter (port x) k t).2=_
    rw [ih _ (by omega),ih _ (by omega),ih _ (by omega),Carrier.advance,
      show (58272:Int)-↑k-2=58272-↑(k+2:Nat) by omega,
      show (58272:Int)-↑k-1=58272-↑(k+1:Nat) by omega]
    exact (show ∀a b c : Bool,localRule (localRule a b c) b c=a by decide) _ _ _

theorem earlyHold (t : Nat) (l : t<span) : wave t=port (tape low) t := by
  have f := generated true true (tape low) t
  rw [←f]
  exact (holding (start _ _ _) _ l).trans (neutral t)

theorem installed (i : Int) (l : bottom≤i) (r : i≤58272) :
    initial wave false i=tape low i := by
  unfold bottom at l
  rw [initial,if_pos r,trace earlyHold _ 0 (by omega),inverse,
    show ((58272:Int)-(↑(58272-i).toNat))=i by omega]
  simp [ray,Rule30.run]

def four (a b c d : Bool) (e : Row) : Row := fun i =>
  if i≤53202 then initial wave false i else if i≤58287 then input a b c d i else e i

theorem blankSide (a b c d : Bool) (e : Row) (i : Int) (r : 58287<i) :
    four a b c d e i=e i := by rw [four,if_neg (by omega),if_neg (by omega)]

theorem west :
    ∃u v : Nat,0<v ∧ u+v≤2^(2*(span*2)) ∧ ∀a b c d : Bool,∀e : Row,
      ∀j : Int,j≤53202-↑u → four a b c d e (j-↑v)=four a b c d e j := by
  obtain ⟨u,v,h,z,g⟩ := Live.fixed
  refine ⟨u,v,h,z,?_⟩
  intro a b c d e i l
  have f := g c d e i (by omega)
  rw [pins,pins,if_pos (by omega),if_pos (by omega)] at f
  rw [four,four,if_pos (by omega),if_pos (by omega)]
  exact f

theorem middle (a b c d : Bool) (e : Row) (i : Int) (l : 53202<i) (r : i≤58287) :
    four a b c d e i=input a b c d i := by rw [four,if_neg (by omega),if_pos r]

theorem literal (a b c d : Bool) (e : Row) :
    let x := four a b c d e
    x 53204=a ∧ x 53203=b ∧ x 58285=c ∧ x 58284=d := by
  have f := prepared a b c d
  dsimp only
  rw [middle _ _ _ _ _ 53204 (by decide) (by decide),
    middle _ _ _ _ _ 53203 (by decide) (by decide),
    middle _ _ _ _ _ 58285 (by decide) (by decide),
    middle _ _ _ _ _ 58284 (by decide) (by decide)]
  exact ⟨f.first,f.second,f.third,f.fourth⟩

theorem unchanged (a b c d : Bool) (e : Row) (j : Int)
    (u : j≠53204) (v : j≠53203) (w : j≠58285) (z : j≠58284) :
    four a b c d e j=four false false false false e j := by
  simp only [four,Twin.fixed a b c d j u v w z]

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge
