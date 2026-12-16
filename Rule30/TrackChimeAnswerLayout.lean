import Rule30.TrackChimeAnswerCells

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

open Pulse137 (short split zeros)

def input (v : Stream) (r : Nat) := blocks v ++ spread (ender v.length r)
def noise (v : Stream) (r : Nat) := plates v ++ write (align v.length r)
def stem (v : Stream) (r : Nat) := false :: (noise v r ++ Z (before v.length r))
def tape (v : Stream) (r : Nat) := stem v r ++ bank ++ Z (after r)
def target (v : Stream) (r : Nat) := 274*R r+137*up v-137*down v
def amount (v : Stream) (r : Nat) := 547*R r+137*up v-137*down v

variable (v : Stream) (r : Nat)

theorem count_bound : up v≤v.length ∧ down v≤v.length := by
  exact ⟨by simpa [up] using FanIn.population (v.map Prod.fst),
    by simpa [down] using FanIn.population (v.map Prod.snd)⟩

theorem bound (h : fits v.length r) : 137*up v<R r ∧ 137*down v<R r := by
  have := count_bound v
  unfold fits at h
  omega

theorem width (h : fits v.length r) :
    (input v r).length+12059+38908*v.length+548*sig v.length r=2188*R r := by
  rw [input,List.length_append,block_size,Rally.spread_size,ender,List.length_append,
    List.length_append,List.length_append,align,List.length_replicate,Z_length,Z_length,
    show [true].length=1 by rfl]
  have := short v.length r
  unfold fits at h
  unfold before after
  omega

theorem pad (h : fits v.length r) : TrackUniform.pad (input v r)=1 := by
  rw [TrackUniform.pad]
  have := width v r h
  unfold sig at this
  omega

theorem first : M.state (false,input v r) 2=(false,tape v r) := by
  have l : (input v r).length%4=1 := by
    rw [input,List.length_append,block_size,Rally.spread_size];omega
  have q : sel (input v r)=sel (blocks v) ++ ender v.length r := by
    rw [input,Rally.sel_append _ _ (by rw [block_size];omega),Rally.spread_sel]
  rw [M,Latch.selected P _ 0 l]
  change (false,[false] ++ write (sel (input v r)))=_
  rw [q,ender,split,split,split,split,Pulse137.zeros,Pulse137.zeros,show write [true]=bank from rfl,
    tape,stem,noise,plates]
  simp only [List.append_assoc,List.cons_append,List.nil_append]



end Rule30.TrackChime.Answer
