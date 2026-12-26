import Rule30.SuccinctWestMux
import Rule30.BobbinRelayRailTwinStageTurnGatedWestEightLogicLatchChain

/-! A single fixed controller for compact positive operands followed by
arbitrary compact data. The first two latch updates have specified pins
and the same physical recurrence persists at every later visit. -/
namespace Rule30.Succinct.West.Latch
open Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated
open WestEight.Command
open Logic.Trio.Latch
set_option Elab.async false
set_option maxHeartbeats 2500000
attribute [local irreducible] Rule30.run

def row := system (Loop.ring Logic.Trio.Latch.code) 14
def input (u v d e : Bool) (w : Word) : Word :=
  .join (.lit (List.ofFn (fun i : Fin 180 => (Wire.patch u v d e).testBit i.val))) w

variable (u v d e : Bool) (w : Word)

theorem sizes :
    (input u v d e w).width=180+w.width ∧
    (input u v d e w).code.length=w.code.length+201 := by
  have x : 7≤Nat.log2 180 := (Nat.le_log2 (by decide)).2 (by decide)
  have y : Nat.log2 180<8 := (Nat.log2_lt (by decide)).2 (by decide)
  simp only [input,Word.width,Word.code,List.length_cons,List.length_append,
    List.length_ofFn,number_length,show Nat.log2 180=7 by omega]
  exact ⟨trivial,by omega⟩

theorem packed : (input u v d e w).packed=Wire.input u v d e w.packed := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Word.packed_bit,Wire.input]
  by_cases l : i<180
  · rw [Logic.fixPrefix _ _ _ _ l]
    simp only [input,Word.bit,Word.lookup,Word.width,List.length_ofFn,if_pos l,
      List.getElem?_ofFn,dif_pos l,Option.getD_some]
  rw [Logic.suffix _ _ _ _ (by omega),Word.packed_bit]
  simp only [input,Word.bit,Word.lookup,Word.width,List.length_ofFn,if_neg l]

theorem install : row (input u v d e w)=Wire.row u v d e w.packed := by
  rw [row,boot,packed]
  rfl

def Start (x : Row) :=
  let a := u && v
  let b := !a && d
  let c := !b && e
  run x 16 1=a ∧ run x 80 (-5)=b ∧ run x 144 (-15)=b ∧
    run x 208 (-21)=c ∧ run x 272 (-31)=c

def Step (x : Row) (k : Nat) :=
  let t := 16+128*k
  let p : Int := 1-16*↑k
  run x (t+48) (p-9)=run x t p ∧
    run x (t+64) (p-6)=
      (!run x t p && (run x (t+48) (p-1) || run x (t+48) (p+2))) ∧
    run x (t+128) (p-16)=run x (t+64) (p-6)

theorem chain : Start u v d e (row (input u v d e w)) := by
  rw [install]
  exact Wire.chain _ _ _ _ _

theorem recurrence (k : Nat) : Step (row (input u v d e w)) k := by
  rw [install]
  exact Wire.continued _ _ _ _ _ _

theorem explicit :
    ∃m : Loader,∀u v d e : Bool,∀w : Word,
      let x := m.explicit.row (input u v d e w).code
      x=row (input u v d e w) ∧ Start u v d e x ∧ ∀k,Step x k := by
  obtain ⟨b,_,h⟩ := common (Loop.ring Logic.Trio.Latch.code) 14
  refine ⟨b.machine,?_⟩
  intro a c f g z
  dsimp only
  rw [h]
  exact ⟨rfl,chain a c f g z,recurrence a c f g z⟩

end Rule30.Succinct.West.Latch
