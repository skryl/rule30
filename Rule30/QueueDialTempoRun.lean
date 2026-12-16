import Rule30.QueueDialTempoAction

/-! The same retiming defines an execution with exact physical waits for every table. Empty tapes have no successor. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Tempo
open Pulse (Word)
open Fast (Clock raw shape)
open Ruler (frame)
open Flare.Focus.Path (live)
open Binary (age parse Move elapsed)
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track (machine thin)
open DoubleRelay.Bobbin.Track.Timing (ten warning)
open QueueVeto.FuseTrack (Trial Ready)
open TrackSignal (atRank)
local notation "program" => TrackSignal.table
local notation "tapeAt" => HiddenTile.Ivy.Fifo.line
local notation "input" => Weave.input
set_option maxRecDepth 4200
set_option maxHeartbeats 180000
open Duplex (Good P block rank)



def timing (p : CTS.Program) (w : Word) (k : Nat) :=
  elapsed p w k+offset k (Flare.Focus.Path.state p w k).tape

variable {p : CTS.Program} {w : Word} {i : Nat} {c : Clock}

theorem init (p : CTS.Program) (w : Word) : timing p w 0=0 := by
  simp [timing,elapsed,Flare.Focus.Path.state,iterateSource,CTS.initial,offset,charge,extra]

theorem reaches (e : c.E=age 0 w) (h : live p w i) :
    c.E+timing p w i=stamp i (Flare.Focus.Path.state p w i).tape := by
  rw [timing,←Nat.add_assoc,(Binary.reaches e h).2.1,delayed];rfl

theorem reading (e : c.E=age 0 w) (h : live p w i) (k : Nat) (v : Word) :
    probe c (raw p).length (c.row (timing p w i)) k v=true ↔ i=k ∧ v=(Flare.Focus.Path.state p w i).tape :=
  parsed (reaches e h) (Binary.reaches e h).2.2 ..

theorem terminal (e : c.E=age 0 w) (h : live p w i) (f : (Flare.Focus.Path.state p w i).tape=[]) (d : Nat) :
    ¬Advances c (shape p) (c.row (timing p w i)) d := by
  rintro ⟨k,b,v,r,_⟩
  rw [show (shape p).sum=(raw p).length from Fast.size _,reading e h,f] at r
  exact List.cons_ne_nil _ _ r.2

theorem move (g : Binary.Loaded c p) (e : c.E=age 0 w) (h : live p w (i+1)) :
    ∃s,2^i≤s ∧ (∀d,Advances c (shape p) (c.row (timing p w i)) d ↔ d=s) ∧
      timing p w i+s=timing p w (i+1) := by
  have u : live p w i := fun j l => h j (by omega)
  obtain ⟨v,_,l⟩ := Binary.reaches e u
  have r := reaches e u
  have f := reaches e h
  rw [Flare.Focus.Path.successor] at f
  have z := h i (by omega)
  obtain ⟨b,y,s⟩ : ∃ b y,Flare.Focus.Path.state p w i=Flare.Focus.cfg p (3*i) (b::y) := by
    cases a : Flare.Focus.Path.state p w i with
    | mk x t =>
      rw [a] at v z
      cases t
      · exact False.elim (z rfl)
      exact ⟨_,_,by rw [Flare.Focus.cfg,←v]⟩
  rw [s,Flare.Focus.step] at f
  rw [s] at r l
  change c.E+timing p w i=stamp i (b::y) at r
  change c.E+timing p w (i+1)=stamp (i+1) (y++Binary.emit p i b) at f
  rw [←step,←r] at f
  exact ⟨_,enough p i b y,action g r l,by omega⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Tempo
