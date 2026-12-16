import Rule30.PentaTwistSignal

/-! The only installer dependencies are lengths and individual raw bits. -/
namespace Rule30.Penta.Slant.Twist
open HiddenTile
open HiddenTile.Balance (base launch)
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

def payloadPatch (x y : Bool) (k : Nat) (w : Word) :=
  List.ofFn fun i : Fin (launch k w.length+116-base k w.length).toNat =>
    board x y k w (base k w.length+↑i.val)

def code (x y : Bool) (k : Nat) : Encoding where
  left := Station.code.left
  right := Station.code.right
  start := fun w => base k w.length
  data := payloadPatch x y k

theorem western (x y : Bool) (k : Nat) (w : Word) (i : Int) (hi : i<launch k w.length) :
    board x y k w i=Balance.board k w i := by
  rw [board,Balance.Socket.panel,if_pos hi]

theorem right (x y : Bool) (k : Nat) (w : Word) (i : Int) (hi : launch k w.length+116≤i) :
    board x y k w i=(tile false).testBit ((i-launch k w.length-116)%26).toNat := by
  rw [board,Balance.Socket.panel,if_neg (by omega),carrier,if_neg (by omega)];rfl

theorem effective (x y : Bool) (k : Nat) (w : Word) : (code x y k).row w=board x y k w := by
  funext i
  rw [Encoding.row]
  dsimp only [code]
  have g : base k w.length≤launch k w.length := by unfold launch Balance.port base;omega
  split
  · rename_i h
    have e : (Balance.code k).row w i=Balance.board k w i := congrFun (Balance.encoded k w) i
    rw [Encoding.row] at e
    dsimp only [Balance.code] at e
    rw [if_pos h] at e
    rw [e,western _ _ _ _ _ (by omega)]
  split
  · simp only [payloadPatch,List.get_eq_getElem,List.getElem_ofFn]
    rw [show base k w.length+↑(i-base k w.length).toNat=i by omega]
  rename_i high
  simp only [payloadPatch,List.length_ofFn] at high
  rw [right _ _ _ _ _ (by omega)]
  simp only [Station.code,Period.read,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn,payloadPatch]
  congr 1;omega

theorem packet (x y : Bool) (k : Nat) (u v : Word) (b : Bool) :
    Strip (board x y k (u++b::v))
      (Balance.position k (u++b::v).length (u.length+1)) 8280 (Balance.block b) := by
  intro i hi
  rw [western _ _ _ _ _ (by unfold Balance.position;omega),←Balance.encoded]
  exact Balance.packet k u v b i hi

theorem length (x y : Bool) (k : Nat) (w : Word) :
    (payloadPatch x y k w).length=486+29700*w.length+5304*k := by
  rw [payloadPatch,List.length_ofFn]
  unfold launch Balance.port base Balance.time;omega

theorem exact (x y : Bool) (u v : Word) :
    Balance.detector.eventually ((code x y (threshold u v)).row (data u v)) ↔
      drains (program x y u v) := by
  rw [effective]
  exact alarm _ _ _ _

end Rule30.Penta.Slant.Twist
