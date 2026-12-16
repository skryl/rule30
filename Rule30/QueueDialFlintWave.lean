import Rule30.QueueDialDawnWarm

/-! On the ray one cell west of the sender, unknown initial voltage enters by XOR. These columns cover both states of the sender and every western phase. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Dusk.Dawn.Flint
open Pulse (Word)
open Fast (Clock)
open Ruler (frame)
local notation "flow" => HiddenTile.Ivy.Fifo.line
set_option maxRecDepth 5200
set_option maxHeartbeats 240000
set_option Elab.async false
open Gong (release)
open DoubleRelay.Bobbin.Track hiding frame
local notation "B" => Penta.Path.begin
local notation "T" => Penta.Path.trace
open Glide (block delay doubled grows early late same next hop)
open Gauge (laps measured push grow)

private def quietBank : List Nat :=
  [0x555562946b9466650555562946b9466650,
   0x5555529454545556855555294545455568,
   0x6aaad35a5a5a555586aaad35a5a5a55558,
   0x55552ad666666aad455552ad666666aad4,
   0x5eaabab55555555345eaabab5555555534,
   0x6155a5ad55555aaaa6155a5ad55555aaaa,
   0x51ae666beaaaa75ae51ae666beaaaa75ae,
   0xaeaeaaa5eaaaab5aeaeaeaaa5eaaaab5ae,
   0x9696aaa9e5554b2969696aaa9e5554b296,
   0x6666554aeaaab54a66666554aeaaab54a6,
   0xaaaaaab2e8555152aaaaaaab2e8555152a,
   0xaaaa955567aa9694aaaaa955567aa9694a]
private def firedBank : List Nat :=
  [0xb33355ad52ad5556ab33355ad52ad5556a,
   0x9999cb5ababab335a9999cb5ababab335a,
   0xab33552969696662aab33552969696662a,
   0xbe66b94aaaaaaccb2be66b94aaaaaaccb2,
   0x95345452b3333a6aa95345452b3333a6aa,
   0xaa61696be66668c61559e969419999739e,
   0xb54aaaa553332a94ab54aaaa553332a94a,
   0xeaeaccd6a66672d6aeaeaccd6a66672d6a,
   0x5a5a667555332ab5a5a5a667555332ab5a,
   0xaaaab32caf99ae52aaaaab32caf99ae52a,
   0xcccce9aaa54d1514acccce9aaa54d1514a,
   0x66665ce7aa985a5af9999a3185567a5a50]

def trail (a : Bool) (i : Fin 12) (t : Nat) :=
  ((if a then firedBank else quietBank)[i.val]!).testBit (t%136)
def wire (a : Bool) (i : Fin 12) (b : Bool) (t : Nat) := b ^^ trail a i t

theorem init (a : Bool) (i : Fin 12) (b : Bool) : wire a i b 0=b := by
  have h := (by decide : ∀c:Bool,∀j:Fin 12,trail c j 0=false) a i
  rw [wire,h,Bool.xor_false]

set_option maxHeartbeats 1000000 in
private theorem cycle :
    ∀a:Bool,∀i:Fin 12,∀t:Fin 136,
      trail a i (t.val+1) =
      (trail a i t.val ^^ ((wheel t.val i ^^ a) || wheel t.val (i+1))) := by
  decide +kernel

theorem advance (a : Bool) (i : Fin 12) (b : Bool) (t : Nat) :
    wire a i b (t+1) =
      localRule (wire a i b t) (wheel t i ^^ a) (wheel t (i+1)) := by
  have h := cycle a i ⟨t%136,by omega⟩
  simp only [trail,wheel,word,Nat.mod_mod,Nat.mod_add_mod,show t%136%68=t%68 by omega] at h
  rw [wire,wire,localRule,Bool.xor_assoc]
  exact congrArg (fun z => b ^^ z) h

theorem repeatWire (a : Bool) (i : Fin 12) (b : Bool) (t : Nat) :
    wire a i b (t+136)=wire a i b t := by simp only [wire,trail,Nat.add_mod_right]

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Dusk.Dawn.Flint
