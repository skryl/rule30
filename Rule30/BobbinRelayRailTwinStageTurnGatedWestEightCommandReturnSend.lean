import Rule30.BobbinRelayRailTwinStageTurnGatedWestEightCommandReturnAdder

/-!
A physical eight-cell key sends the isolated carry to the contact, with an optional complement.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Return
open Plan.Packed
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

def keyByte (z : Bool) := if z then 20 else 21

theorem relayCheck : ∀z : Bool,∀i : Fin 8,
    let w := i.val*256+keyByte z
    (evolve w 5).testBit 0=(w.testBit 8 ^^ z) := by
  decide +kernel

/-- A five-tick XOR relay independent of every cell east of
its input. This is a local rule on arbitrary infinite rows. -/
theorem relay (x : Row) (a : Int) (z : Bool) (h : word x a 8=keyByte z) :
    Rule30.run x 5 (a+5)=(x (a+8) ^^ z) := by
  let w := word x a 11
  have l : w<2048 := pack_lt _ _
  have g : w%256=keyByte z := (restrictWord x a (m:=8) (n:=11) (by decide)).trans h
  have e := relayCheck z ⟨w/256,by omega⟩
  dsimp only at e
  rw [show w/256*256+keyByte z=w by omega] at e
  have f := clock _ _ _ _ (takeWord x a 11) 5 0 (by decide)
  rw [show a+↑(0:Nat)+↑(5:Nat)=a+5 by omega] at f
  rw [←f,e]
  have q := takeWord x a 11 8 (by decide)
  rw [show a+↑(8:Nat)=a+8 by omega] at q
  rw [q]

theorem backTable : ∀u v z : Bool,∀i : Fin 8,
    (evolve (stripWord u v z) 3).testBit i.val=(keyByte z).testBit i.val := by
  decide +kernel

theorem loaded (u v z : Bool) :
    word (Rule30.run (initial u v z) 5715) (-720) 8=keyByte z := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases l : i<8
  · rw [takeWord _ _ _ _ l]
    have g := corner u v z 3 i (by omega)
    rw [show (-723:Int)+↑i+↑(3:Nat)= -720+↑i by omega] at g
    exact g.trans (backTable u v z ⟨i,l⟩)
  rw [word,pack_bit,decide_eq_false l,Bool.false_and]
  have g : 2^8≤2^i := Nat.pow_le_pow_right (by decide) (by omega)
  exact (Nat.testBit_lt_two_pow (by unfold keyByte;split <;> omega)).symm

theorem carry (u v z : Bool) :
    Rule30.run (initial u v z) 5720 (-715)=((u && v) ^^ z) := by
  have g := relay _ _ _ (loaded u v z)
  have a := (halfAdder u v z).1
  change Rule30.run (initial u v z) (5715+5) ((-720:Int)+5)=_
  rw [Rule30.run_add,g,show (-720:Int)+8= -712 by decide,a]

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Return
