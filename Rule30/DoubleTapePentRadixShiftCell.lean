import Rule30.DoubleTapePentRadixShiftGate

/-! The same two guarded pulse choices select this gate.
A live edit changes the fixed-width data command while preserving
the entire remaining program. -/
namespace Rule30.HiddenTile.Holly.Home.Radix.Triple.Shift.Cell
open Tally (keyBit shell span guardBit shellBits commandBits shield safeFirst firstPath)
open Ivy.Bud (Stored)
open Rule30.Packet (Has)
open Routing.Op (LeftEq readied ready recover)
open Hub (replace)
open Recurrent (frame)

def Contact (x y : Row) (i : Value) (v : Bool) :=
  Stored x (batch (second v) y) (span i) (shell i)
def rest (y : Row) := batch (10131::List.replicate 5 327684) y

set_option maxRecDepth 7000
variable {x y : Row} {i : Value} {v : Bool}

theorem emit (g : Packet x (gate v y) i) : Contact (frame x 18) y i v :=
  route (y:=batch (second v) y) safeFirst g (firstPath i)

theorem Contact.read (g : Contact x y i v) : Packet (frame x 7) y (target i v) :=
  route (y:=y) (safeSecond v) g (secondPath i v)

theorem Contact.command (g : Contact x y i v) :
    Has x (-19) 19 (keyBit v) ∧ ∀j : Int,j<0 → run x 13 (j-6)=rest y j := by
  obtain ⟨h,r⟩ := readied (y:=rest y) (shielded (guardBit v)) g.base
  refine ⟨h,fun j l => ?_⟩
  rw [show j-6=j+13-19 by omega];exact r _ l

theorem Contact.pins (g : Contact x y i v) :
    x (-5)=v ∧ x 4=i.val.testBit 2 ∧ x 6=i.val.testBit 1 ∧ x 7=i.val.testBit 0 := by
  obtain ⟨s,a,b,c⟩ := shellBits i
  exact ⟨(g.command.1 14 (by decide)).symm.trans (commandBits v).1,
    (g.word 4 (by omega)).symm.trans a,(g.word 6 (by omega)).symm.trans b,
    (g.word 7 (by omega)).symm.trans c⟩

theorem Contact.changed (g : Contact x y i v) (b : Bool) :
    Has (replace x (-5) b) (-19) 19 (keyBit b) := by
  intro k l
  by_cases e : k=14
  · subst k;rw [(commandBits b).1,replace,if_pos (by decide)]
  rw [replace,if_neg (by omega),←g.command.1 _ l]
  exact ((commandBits b).2 ⟨k,l⟩ e).trans ((commandBits v).2 ⟨k,l⟩ e).symm

theorem Contact.saved (g : Contact x y i v) (b : Bool) :
    Has (replace x (-5) b) 0 (span i) (shell i) := by
  intro k l
  rw [replace,if_neg (by omega),g.word _ l]

theorem Contact.same (g : Contact x y i v) (b : Bool) (t : Nat) (l : t≤13)
    (j : Int) (h : j< -19+↑t) : run (replace x (-5) b) t j=run x t j := by
  induction t generalizing j with
  | zero => exact if_neg (by omega)
  | succ t ih =>
    have eq (a : Int) (u : a< -19+↑t+2) :
        run (replace x (-5) b) t a=run x t a := by
      by_cases w : a< -19+↑t
      · exact ih (by omega) _ w
      let k : Fin 2 := ⟨(a+19-↑t).toNat,by omega⟩
      have r : a= -19+↑t+↑k.val := by unfold k;dsimp;omega
      have q := (shellBits i).1
      have m := (g.command.1.append g.word).after (m:=2) t (by omega)
      have n := ((g.changed b).append (g.saved b)).after (m:=2) t (by omega)
      rw [r,←m _ k.isLt,←n _ k.isLt]
      exact (shield i ⟨t,by omega⟩ k b).trans (shield i ⟨t,by omega⟩ k v).symm
    rw [run,run,Rule30.step,Rule30.step,eq _ (by omega),eq _ (by omega),eq _ (by omega)]

theorem Contact.set (g : Contact x y i v) (b : Bool) :
    Contact (replace x (-5) b) y i b := by
  refine ⟨fun j l => ?_,g.saved b⟩
  have s := shielded (guardBit b)
  obtain ⟨p,q⟩ := ready s (rest y)
  apply recover (x:=replace x (-5) b) (n:=(-j).toNat) s (g.changed b) p _ j _ l
  · intro k _ r
    rw [q k r]
    change run _ 13 (k+13-19)=_
    rw [show k+13-19=k-6 by omega,g.same _ _ (by decide) _ (by omega),g.command.2 _ r]
  change -(↑(19+(-j).toNat):Int)≤j
  omega

theorem path (s : Map) (d : Bool) :
    Path 25 (leaving s) (leaving (fun i => target (s i) d)) (gate d) := by
  constructor
  · intro x y j l h
    apply batchSame _ safeFirst l
    intro k a b
    change j+19*↑(18:Nat)≤k at a
    apply batchSame _ (safeSecond d) b
    intro r u w
    change k+19*↑(7:Nat)≤r at u
    exact h r (by omega) w
  · intro x y i h
    have q := (emit (i:=s i) (y:=y) h).read
    rwa [←Recurrent.frame_add] at q
  intro x y z i r j t g h l e
  exact sameWest g.base h.base (by omega)

end Rule30.HiddenTile.Holly.Home.Radix.Triple.Shift.Cell
