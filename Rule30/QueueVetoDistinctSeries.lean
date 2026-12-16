import Rule30.QueueVetoBothResult

/-! One western Tidepool receiver through an arbitrary finite
sequence of sufficiently remote interventions. All sites in
a shot are expressed in unshifted stationary source coordinates.
An empty edit flag just leaves the ordinary evolution running. -/
namespace Rule30.QueueVeto.Distinct
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue.Fast (Top)
open HiddenTile.Ivy.Fifo (Word line)
open Penta
open Penta.Needle (Counts Loaded Stamp View Key)
open Penta.Match.Tide (Lane)
open Both (program word initial tape answer rankBit touch)
open Pin.Passage (Verdict)
open Tidepool (Pool)
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

structure Shot where
  wait : Nat
  tail : Nat
  site : Nat
  flip : Bool
  aligned : (wait+tail)%11=0
  remote : 8+tail≤site

namespace Shot

variable (s : Shot)

def span := s.wait+s.tail

def after (x : Row) (o : Int) :=
  run (touch x s.wait (↑s.site+o) s.flip) s.tail

def atTime (x : Row) (o : Int) (v : Nat) :=
  if v<s.wait then run x v else run (touch x s.wait (↑s.site+o) s.flip) (v-s.wait)

def change (w : Nat) := Both.Packed.change w s.wait s.site s.flip s.tail

theorem reset {x : Row} (p : Pool x) : Pool (s.after x 0) :=
  Both.fresh p s.aligned (by have g := s.remote;omega) _

theorem pack {x : Row} {w : Nat} (p : Pool x) (h : Lane x w) :
    Lane (s.after x 0) (s.change w) := Both.Packed.changed h p _ s.remote

end Shot

namespace Series

def time : List Shot → Nat
  | [] => 0
  | s::ss => s.span+time ss

def schedule (o : Int) : List Shot → Row → Row
  | [],x => x
  | s::ss,x => schedule o ss (s.after x o)

def packed : List Shot → Nat → Nat
  | [],v => v
  | s::ss,v => packed ss (s.change v)

def movie (o : Int) : List Shot → Row → Nat → Row
  | [],x,t => run x t
  | s::ss,x,t => if t<s.span then s.atTime x o t else movie o ss (s.after x o) (t-s.span)

variable (ss : List Shot)

theorem aligned : time ss%11=0 := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    have h : s.span%11=0 := s.aligned
    rw [time]
    omega

theorem late (o : Int) (x : Row) {t : Nat} (l : time ss≤t) :
    movie o ss x t=run (schedule o ss x) (t-time ss) := by
  induction ss generalizing x t with
  | nil => rfl
  | cons s ss ih =>
    rw [time] at l
    rw [movie,if_neg (by omega),ih _ (by omega),schedule,time,Nat.sub_sub]

theorem runs {x : Row} {v : Nat} (p : Pool x) (h : Lane x v) :
    Pool (schedule 0 ss x) ∧ Lane (schedule 0 ss x) (packed ss v) := by
  induction ss generalizing x v with
  | nil => exact ⟨p,h⟩
  | cons s ss ih => exact ih (s.reset p) (s.pack p h)

theorem reading {x : Row} {v t : Nat} (p : Pool x) (h : Lane x v) (l : time ss≤t) :
    Lane (movie 0 ss x t) (Both.Packed.advance (packed ss v) (t-time ss)) := by
  rw [late _ _ _ l]
  exact Both.Packed.lane (runs ss p h).2 (runs ss p h).1 _

theorem natural (o : Int) (x : Row) (h : ∀s∈ss,s.flip=false) (t : Nat) :
    movie o ss x t=run x t := by
  induction ss generalizing x t with
  | nil => rfl
  | cons s ss ih =>
    have e := h s (by simp)
    rw [movie]
    split
    · rw [Shot.atTime]
      split
      · rfl
      rw [touch,e,if_neg (by decide),←run_add,Nat.add_sub_of_le (by omega)]
    rw [ih _ (fun j f => h j (by simp [f])),Shot.after,touch,e,if_neg (by decide),
      ←run_add,←run_add,show s.wait+(s.tail+(t-s.span))=t by unfold Shot.span at *;omega]

end Series

end Rule30.QueueVeto.Distinct
