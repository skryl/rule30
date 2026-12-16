import Rule30.TrackChimeAnswerReply

namespace Rule30.TrackChime.Answer
open Rule30.DoubleRelay.Bobbin.Track hiding frame
open Rule30.DoubleRelay.Bobbin
open Rule30.HiddenTile.Ivy.Fifo (Word)
open Rule30.Quick.Seven.Library
open Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 1024
set_option maxRecDepth 6000
open Weave (Machine State)
open Rally (sel spread)
open FanIn (pop Spike)
open Steer.Duet (Send First read flight)
open Pulse137 (P M bank lead weight write valid Clear sig align R fits before after ender cap
  guard packed tailBits Terminal Lane Safe)

/-! One pair per physical block, at offsets 166 and 170.
Each rise or fall changes the logical width by exactly 137. -/

def tile (p : Pair) : Word := List.ofFn (fun i : Fin 548 => cell p i.val)
def blocks : Stream → Word
  | [] => cap
  | p::s => tile p ++ blocks s
def up (s : Stream) := pop (s.map Prod.fst)
def down (s : Stream) := pop (s.map Prod.snd)
def glyph : Pair → Nat
  | (false,false) => 0xa40fc2f4e82fcbd1a87705ecec2d93b1b9
  | (false,true)  => 0xa40fc2f4e82fcbd1a87705e8ec2d93b1b9
  | (true,false)  => 0xa40fc2f4e82fcbd1a87705eeec2d93b1b9
  | (true,true)   => 0xa40fc2f4e82fcbd1a87705eaec2d93b1b9
def symbol (p : Pair) := packed 137 (glyph p)
def plates (v : Stream) := write (sel (blocks v))

theorem tile_size (p : Pair) : (tile p).length=548 := List.length_ofFn

theorem block_size (v : Stream) : (blocks v).length=548*v.length+144 := by
  induction v with
  | nil => exact Pulse137.cap_size
  | cons p v ih => rw [blocks,List.length_append,tile_size,ih,List.length_cons];omega

theorem read_tile (p : Pair) : sel (tile p)=symbol p := by
  have z : ∀a b : Bool,∀i : Fin 137,cell (a,b) (4*i.val+2)=
      (glyph (a,b)).testBit i.val := by decide +kernel
  apply List.ext_getElem?
  intro i
  rw [sel,pick_at_of_pos (by decide),tile,symbol,packed,List.getElem?_ofFn,List.getElem?_ofFn]
  by_cases h : i<137
  · rw [dif_pos (by omega),dif_pos h]
    exact congrArg some (z p.1 p.2 ⟨i,h⟩)
  rw [dif_neg (by omega),dif_neg h]

theorem mass (p : Pair) :
    (write (symbol p)).length+137*p.2.toNat=9864+137*p.1.toNat := by
  rw [Pulse137.written]
  rcases p with ⟨a,b⟩
  cases a <;> cases b <;> decide +kernel

theorem checked (p : Pair) : Clear 0 (write (symbol p)) := by
  apply Pulse137.clear
  rcases p with ⟨a,b⟩
  cases a <;> cases b <;> decide +kernel

theorem prepend (p : Pair) (v : Stream) : plates (p::v)=write (symbol p)++plates v := by
  rw [plates,blocks,Rally.sel_append _ _ (by rw [tile_size]),read_tile,Pulse137.split];rfl

theorem output_size (v : Stream) :
    (plates v).length+137*down v=9864*v.length+2913+137*up v := by
  induction v with
  | nil => rw [plates,blocks,Pulse137.read_cap,Pulse137.tail_size];rfl
  | cons p v ih =>
    rw [prepend,List.length_append,List.length_cons,
      show up (p::v)=p.1.toNat+up v from rfl,
      show down (p::v)=p.2.toNat+down v from rfl]
    have := mass p
    omega

theorem output_clear (v : Stream) : Clear 0 (plates v) := by
  induction v with
  | nil => rw [plates,blocks,Pulse137.read_cap];exact Pulse137.tail_check
  | cons p v ih => rw [prepend];exact Pulse137.join (checked p) (by have := mass p;omega) ih

end Rule30.TrackChime.Answer
