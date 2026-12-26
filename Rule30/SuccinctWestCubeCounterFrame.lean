import Rule30.SuccinctWestCubeCounterShift

/-! A common phase for both directions of the upper pair, shortly
before the moving two-site clock produces the enable bit. -/
namespace Rule30.Succinct.West.Wave.Cube.Counter.Six
open Plan.Packed
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 14000
attribute [local irreducible] Rule30.run

def frame (up : Bool) : Nat :=
  if up then 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffffffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000000000000000ffffffffffffffff0000000000000000ffffffffffffffff00000000ffffffffffffffff00000000ffff0000ffffffffffffffff00000000ffff00000000ffff0000ffff0000ffffffffffffffff0000ffff0000ffff00000000ff0000ff00ffff0000ff00ffff0000ffff00ff0000ffff00ff00ff00ff00ff0000ffffff00ffffff00ffffff00ff000000ff000000ff0000ff00ffffff000000ffff00ff0000ff00ffff00ffff00ff00ff00ff00ffff0000ff00000000ffff00000000ffffffff00ffff000000ff00ff00ffffffffffffff0000ff0000000000aaaa55aaaa5555aa55aa5555aa55aaaaaa555555aaaaaaaaaaaa5555aa5555aa333366336699cccc6633336666cc3366666633999999cc3333996699669999990fc3f05a69960f5a3cf0c369965a5a3cf0c3a50fa5a569693cf0690f5af0c33c
  else 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffffffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000000000000000ffffffffffffffff0000000000000000ffffffffffffffff00000000ffffffffffffffff00000000ffff0000ffffffffffffffff00000000ffff00000000ffff0000ffff0000ffffffffffffffff0000ffff0000ffff00000000ff0000ff00ffff0000ff00ffff0000ffff00ff0000ffff00ff00ff00ff00ff0000ffffff00ffffff00ffffff00ff000000ff000000ff0000ff00ffffff0000000000ff00ffff00ff0000ff0000ff00ff00ff00ff0000ffff00ffffffff0000ffff0000ff00ffff00ff000000ffffff00ff00ff00ffff00ffffff0000000000ff555555aa5555aaaaaa55aaaaaa5555aa55aa5555aa55aaaa5555aaaa5555aaaa33339933cc336633cc3333336633cc336699993333cc993366993366669966ccf0965ac30ff00f693c96960f693c3ca55a0f5a5a69a50f0f5a3c5a0f965a3cc3

def state (up q : Bool) (b : Fin 4) : Nat :=
  match up, q, b.val with
  | false, false, 0 => 0x6600f1e
  | false, false, 1 => 0x6600f1d
  | false, false, 2 => 0x6600f1f
  | false, false, _ => 0x6600f1c
  | false, true, 0 => 0x6600f6c
  | false, true, 1 => 0x6600f6e
  | false, true, 2 => 0x6600f6d
  | false, true, _ => 0x6600f6f
  | true, false, 0 => 0x6600f04
  | true, false, 1 => 0x6600f06
  | true, false, 2 => 0x6600f05
  | true, false, _ => 0x6600f07
  | true, true, 0 => 0x6600f76
  | true, true, 1 => 0x6600f75
  | true, true, 2 => 0x6600f77
  | true, true, _ => 0x6600f74

theorem result : ∀up,rounds 29 (bundle (if up then 7 else 1)) 9=frame up := by
  decide +kernel

theorem columns : ∀up q b,∀i : Fin 29,
    bit 256 (frame up) i.val (lane q (pack (select up) b)+48)=(state up q b).testBit i.val := by
  decide +kernel

theorem checkpoint {x : Row} {o : Int} {up q : Bool} {b : Fin 4} (h : Register x o up q b) :
    Transport.View 29 25 (run x 30552) (o-6+30552) (state up q b) := by
  have l := small q (pack (select up) b)
  have z := spin (bridge (display h) l 3 (by decide)) (by omega) 9
  have s : ∀up b,batch (pack (select up) b)=(if up then 7 else 1) := by decide +kernel
  rw [s,result,←run_add,show 8576*3+536*9=30552 by decide,
    show o-6+↑(8576*3:Nat)+↑(536*9:Nat)=o-6+30552 by omega] at z
  refine ⟨fun i gi => (z.1 _ gi).symm.trans (columns up q b ⟨i,gi⟩),fun i => ?_⟩
  rw [z.2]
  unfold Transport.supply pattern
  rw [show (3:Int)+↑(25:Nat)+↑i=28+↑(9*0+i:Nat) by omega]

end Rule30.Succinct.West.Wave.Cube.Counter.Six
