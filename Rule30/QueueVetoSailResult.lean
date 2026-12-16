import Rule30.QueueVetoSailPayload

/-! The bare six-bit alarm on the ordinary Swell family already
extends to arbitrary Surf payloads. Here all the edited paths
also have complete physical continuations. One diagnostic report
anticipates the empty appointment. Every ordinary report follows it. -/
namespace Rule30.QueueVeto.Sail
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue.Fast (Top)
open HiddenTile.Ivy.Fifo (Word line)
open Penta
open Penta.Needle (Counts Loaded Stamp View Key)
open Watched.Control.Motion.Vault (Ray.walk)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
open Swell (answer due)
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
open Rotor.Front.Pair.Compass.Queue.Flare.Tidepool (Guard guard neighborhood)
open Rotor.Front.Pair.Compass.Queue.Flare.Tidepool.Watch
  (Plan outside path flip word sensor switched good result First mark heard silence contact)
open Rule30.Penta.Match.Tide renaming Lane → TapeLane
open Rule30.TideKernel.Watch (tone mode)
open Swell (plan expected report)
open HiddenTile.Ivy.Fifo (cursor table)

def remaining (p q : Bool) := if p then (if q then 3 else 2) else 1

theorem emptyAt (a b : Bool) (w : Word) (p q : Bool) (h : answer p q=true) :
    let y := iterateSource CTS.next (Surf.second a b w p q)
    (y (remaining p q)).tape=[] ∧ ∀k<remaining p q,(y k).tape≠[] := by
  let y := iterateSource CTS.next (Surf.second a b w p q)
  have e : (y (remaining p q)).tape=[] ∧ ∀k : Fin (remaining p q),(y k.val).tape≠[] := by
    unfold y
    cases p <;> cases q <;> first | contradiction | refine ⟨rfl,?_⟩
    all_goals
      rintro ⟨_|_|_|k,l⟩ <;>
        first | (unfold remaining at l;simp at l <;> omega) | (intro e;cases e)
  exact ⟨e.1,fun k l => e.2 ⟨k,l⟩⟩

def anticipates (a b i j : Bool) := a && (!b) && (!i) && j

theorem comparison : ∀a b i j,expected a b i j=true →
    let k := 2+remaining (a ^^ i) (b ^^ j)
    if anticipates a b i j then report a b i<1+Needle.base k k
    else 1+Needle.base k k+5<report a b i := by decide +kernel

namespace Job

variable (u : Job)

def finish := remaining u.p u.q
def emptyTick := 1+(u.stamp (2+u.finish)).date

theorem exhausted (h : u.halt=true) :
    u.tape u.finish=[] ∧ ∀k<u.finish,u.tape k≠[] :=
  emptyAt u.a u.b u.w u.p u.q h

theorem emptyDate (h : u.halt=true) :
    u.emptyTick=1+Needle.base (2+u.finish) (2+u.finish) := by
  obtain ⟨e,g⟩ := u.exhausted h
  rw [emptyTick,(u.ready u.finish g).1,e]
  simp [Needle.book,Needle.pack]

theorem timing (h : u.halt=true) :
    if anticipates u.a u.b u.i u.j then report u.a u.b u.i<u.emptyTick
    else u.emptyTick+5<report u.a u.b u.i := by
  rw [u.emptyDate h]
  exact comparison u.a u.b u.i u.j h

theorem first (h : u.halt=true) : First u.column (report u.a u.b u.i) :=
  (Surf.preserved u.a u.b u.w).first u.i u.j h

theorem silent (h : u.halt=false) (t : Nat) : u.column t=tone t :=
  (Surf.preserved u.a u.b u.w).quiet u.i u.j h t

theorem continues (h : u.halt=false) (n : Nat) :
    n≤(u.stamp (2+n)).date := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have g := u.order n (u.live h n)
    exact Nat.lt_of_le_of_lt ih (Nat.lt_trans g.1 g.2)

theorem original (i : u.i=false) (j : u.j=false) :
    u.stamp=Surf.stamp u.a u.b u.w ∧ u.column=fun t => run u.raw t 6 := by
  constructor
  · rw [stamp,u.ordinaryView i j];rfl
  funext t
  rw [column,u.natural i j]

theorem integrated :
    (heard u.column ↔ Halts CTS.next CTS.halted u.second) ∧
    (∀n,u.tape n≠[] →
      u.movie (1+(u.stamp (2+n)).date)
        (u.rank (2+n)+↑(1+(u.stamp (2+n)).date:Nat))=(u.tape n).head?.getD false) ∧
    (u.halt=false → ∀n,u.column n=tone n ∧ n+8≤11*(u.tape n).length ∧
      n≤(u.stamp (2+n)).date) ∧
    (u.halt=true → First u.column (report u.a u.b u.i) ∧ u.tape u.finish=[] ∧
      (anticipates u.a u.b u.i u.j=false → u.emptyTick+5<report u.a u.b u.i)) := by
  refine ⟨u.verdict,u.heads,fun h n => ⟨u.silent h n,u.growth h n,u.continues h n⟩,?_⟩
  intro h
  refine ⟨u.first h,(u.exhausted h).1,?_⟩
  intro l
  have g := u.timing h
  rwa [if_neg (by simp [l])] at g

end Job

end Rule30.QueueVeto.Sail
