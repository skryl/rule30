import Rule30.QueueDialPortalClock

/-! Unique routes and exact physical command windows at every scale. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Portal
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
open ForwardLoom.B67.Parity (pair leaves tile stride)
local notation "vote" => ForwardLoom.Bobbin.Dispatch.parity
local notation "pulse" => ForwardLoom.B67.Parity.Pulse
local notation "fits" => ForwardLoom.B67.Parity.Fits
local notation "encode" => ForwardLoom.B67.Parity.code
local notation "zeros" => Track.Z


variable (U : Nat)

theorem fixedAction {c : Clock} {p : CTS.Program} (g : Binary.Loaded c p) {n k : Nat} {b : Bool} {v : Word}
    (e : c.E+n=stamp U k (b::v)) (l : (b::v).length≤Binary.capacity c (raw p).length k) (d : Nat) :
    Advances U c (shape p) (c.row n) d ↔ d=cost U p k b v := by
  have a : (shape p).sum=(raw p).length := Fast.size _
  constructor
  · rintro ⟨j,f,u,z,rfl⟩
    rw [a] at z
    obtain ⟨rfl,r⟩ := (parsed U e l _ _).mp z
    obtain ⟨rfl,rfl⟩ := List.cons.inj r
    rw [Binary.duration _ g];rfl
  rintro rfl
  exact ⟨k,b,v,by rw [a];exact (parsed U e l ..).mpr ⟨rfl,rfl⟩,by rw [Binary.duration _ g];rfl⟩

def timing (p : CTS.Program) (w : Word) (k : Nat) :=
  elapsed p w k+dwell U k

variable {p : CTS.Program} {w : Word} {i : Nat} {c : Clock}

theorem init (p : CTS.Program) (w : Word) : timing U p w 0=0 := by
  simp [timing,elapsed,Flare.Focus.Path.state,iterateSource,CTS.initial,dwell]

theorem reaches (e : c.E=age 0 w) (h : live p w i) :
    c.E+timing U p w i=stamp U i (Flare.Focus.Path.state p w i).tape := by
  rw [timing,←Nat.add_assoc,(Binary.reaches e h).2.1,stamp]

theorem reading (e : c.E=age 0 w) (h : live p w i) (k : Nat) (v : Word) :
    probe U c (raw p).length (c.row (timing U p w i)) k v=true ↔ i=k ∧ v=(Flare.Focus.Path.state p w i).tape :=
  parsed U (reaches U e h) (Binary.reaches e h).2.2 ..

theorem terminal (e : c.E=age 0 w) (h : live p w i) (f : (Flare.Focus.Path.state p w i).tape=[]) (d : Nat) :
    ¬Advances U c (shape p) (c.row (timing U p w i)) d := by
  rintro ⟨k,b,v,r,_⟩
  rw [show (shape p).sum=(raw p).length from Fast.size _,reading U e h,f] at r
  exact List.cons_ne_nil _ _ r.2

theorem move (g : Binary.Loaded c p) (e : c.E=age 0 w) (h : live p w (i+1)) :
    ∃s,extra U i≤s ∧ (∀d,Advances U c (shape p) (c.row (timing U p w i)) d ↔ d=s) ∧
      timing U p w i+s=timing U p w (i+1) := by
  have u : live p w i := fun j l => h j (by omega)
  obtain ⟨v,_,l⟩ := Binary.reaches e u
  have r := reaches U e u
  have f := reaches U e h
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
  change c.E+timing U p w i=stamp U i (b::y) at r
  change c.E+timing U p w (i+1)=stamp U (i+1) (y++Binary.emit p i b) at f
  rw [←step,←r] at f
  exact ⟨cost U p i b y,Nat.le_add_left _ _,fixedAction U g r l,by omega⟩

def Route (c : Clock) (s : List Nat) : Nat → Nat → Prop
  | 0,t => t=0
  | j+1,t => ∃u d,Route c s j u ∧ Advances U c s (c.row u) d ∧ t=u+d

theorem route {p : CTS.Program} {c : Clock} {w : Word}
    (g : Binary.Loaded c p) (e : c.E=age 0 w) (j t : Nat) :
    Route U c (shape p) j t ↔ live p w j ∧ t=timing U p w j := by
  induction j generalizing t with
  | zero =>
    rw [Route,init]
    exact ⟨fun h => ⟨fun _ l => (Nat.not_lt_zero _ l).elim,h⟩,And.right⟩
  | succ j ih =>
    rw [Route]
    constructor
    · rintro ⟨u,d,h,v,rfl⟩
      obtain ⟨a,rfl⟩ := (ih u).mp h
      have l : live p w (j+1) := by
        intro i b
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ b) with rfl|p
        · exact fun f => terminal U e a f _ v
        exact a i p
      obtain ⟨r,_,z,b⟩ := move U g e l
      rw [(z _).mp v]
      exact ⟨l,b⟩
    rintro ⟨l,rfl⟩
    obtain ⟨r,_,z,b⟩ := move U g e l
    exact ⟨_,r,(ih _).mpr ⟨fun i a => l i (by omega),rfl⟩,(z r).mpr rfl,b.symm⟩


end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Portal
