import Rule30.TrackLyricInput
import Rule30.PentaTollEastStrikeGridFiltered
import Rule30.TwoCM

/-! One unedited orbit. Both the moving reads and the stationary
admission law are unconditional. The relation between the requested
and actual pairs is a hypothesis, explicitly including startup. -/
namespace Rule30.TrackLyric.Sender
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word line)
open TrackDuet (Ongoing)
open Penta.Toll.East
open DoubleRelay.Bobbin DoubleRelay.Bobbin.Track
set_option Elab.async false
set_option maxHeartbeats 650000
set_option maxRecDepth 1500

def wire (e : Encoding) (aux : Word → Word) : Encoding :=
  {e with start := fun u => e.start (patch u (aux u)),data := fun u => e.data (patch u (aux u))}

theorem wireRow (e : Encoding) (aux : Word → Word) (u : Word) :
    (wire e aux).row u=e.row (patch u (aux u)) := rfl

def install := wire StrikeGrid.lyric

theorem rowEq (aux : Word → Word) (u : Word) :
    (install aux).row u=StrikeGrid.lyric.row (patch u (aux u)) :=
  wireRow _ _ _

theorem mounted (aux : Word → Word) (u : Word) :
    East ((install aux).row u) u (aux u) := by
  rw [rowEq]
  exact StrikeGrid.east (patch u (aux u))

theorem words (aux : Word → Word) (u : Word) (t : Nat) :
    let x := (install aux).row u
    StrikeGrid.single x t ↔ ∃i,t=524288*i+70515 ∧ StrikeGrid.valid x i := by
  dsimp only
  rw [rowEq]
  exact StrikeGrid.oneSite _ _

def pickup (x : Row) (i : Nat) :=
  run x (524288*i+69108) 168=true ∧ run x (524288*i+69116) 165=false

/-- The old optional date with a legal nonnegative slew also uses
the physical mask. Here the date is in ticks and i is in slots. -/
theorem legacy (P : CTS.Program) (u : Word) (k : Nat) (x : Row) :
    let w := line P u k
    let i := Slew.stamp (2^39*Z P u k) (Queue.body w+1)
    optional (Z P u k)+Slew.lag (Queue.body w+1)=524288*i ∧
      (StrikeGrid.valid x i ↔ w.length≤10 ∧ pickup x i) := by
  refine ⟨Slew.aligned _ _,?_⟩
  dsimp only [StrikeGrid.valid,pickup]
  rw [Slew.admitted]

def delivered (P : CTS.Program) (x : Row) (n m : Nat) (delay : Nat → Nat) (k : Nat) :=
  offer P x n m k+14*delay k

/-- No constraints on single highs or on unrelated pairs outside
the admitted residue. Delivery is required only for retained
commands whose requested slot has the admitted phase. -/
def Traffic (P : CTS.Program) (x : Row) (n m : Nat) (keep : Nat → Bool) (delay : Nat → Nat) :=
  (∀i,i%14=5 → pickup x i → ∃k,keep k=true ∧ i=delivered P x n m delay k) ∧
  (∀k,keep k=true → delivered P x n m delay k%14=5 → pickup x (delivered P x n m delay k))

def Frequent (keep : Nat → Bool) := ∀r,∃j,keep (r+40*j)=true

theorem everyFortyOne : Frequent (fun k => decide (k%41=0)) := by
  exact fun r => ⟨r,decide_eq_true (by omega)⟩

variable {aux : Word → Word} {P : CTS.Program} {u : Word}
  {keep : Nat → Bool} {delay : Nat → Nat}
  (q : Ongoing P u)
  (w : Traffic P ((install aux).row u) u.length (aux u).length keep delay)

include q in
theorem deliveryBound (aux : Word → Word) (delay : Nat → Nat) (k : Nat) :
    13*(u.length+k+1)+5≤
      delivered P ((install aux).row u) u.length (aux u).length delay k := by
  have a := lower P u k
  have b := limits (TrackChorus.A P u k)
  rw [delivered,offer,age (mounted aux u) q]
  omega

include q w in
/-- An actual pair at the very first open slot would refute the
traffic law, for every choice of omissions and delays. -/
theorem startup : ¬pickup ((install aux).row u) 5 := by
  intro p
  obtain ⟨k,_,h⟩ := w.1 5 (by decide) p
  have := deliveryBound q aux delay k
  omega

include q w in
theorem reports (t : Nat) :
    let x := (install aux).row u
    StrikeGrid.single x t ↔ ∃k,keep k=true ∧ (line P u k).length≤10 ∧
      t=524288*delivered P x u.length (aux u).length delay k+70515 := by
  let x := (install aux).row u
  have f : StrikeGrid.single x t ↔ ∃i,t=524288*i+70515 ∧ StrikeGrid.valid x i := by
    dsimp only [x]
    rw [rowEq]
    exact StrikeGrid.oneSite (patch u (aux u)) t
  refine f.trans ?_
  constructor
  · rintro ⟨i,rfl,a,b⟩
    obtain ⟨k,c,rfl⟩ := w.1 i a b
    exact ⟨k,c,(accepted (mounted aux u) q k (delay k)).mp a,rfl⟩
  rintro ⟨k,c,d,rfl⟩
  have ok := (accepted (mounted aux u) q k (delay k)).mpr d
  exact ⟨_,rfl,ok,w.2 k c ok⟩

def after (x : Row) (t : Nat) := ∃s,t≤s ∧ StrikeGrid.single x s

variable {Q v : Word} {H : Prop} (g : Latch.Emitter Q v H)
  (a : Traffic (Latch.table Q) ((install aux).row (Weave.input v))
    (Weave.input v).length (aux (Weave.input v)).length keep delay)

include g a in
theorem safe (t : Nat) : after ((install aux).row (Weave.input v)) t → H := by
  rintro ⟨s,_,event⟩
  obtain ⟨k,_,l,_⟩ := (reports g.ongoing a s).mp event
  apply Classical.byContradiction
  intro h
  exact Nat.not_lt.mpr l (TrackAria.silence g h k)

include g a in
theorem detects (f : Frequent keep) (t : Nat) :
    after ((install aux).row (Weave.input v)) t ↔ H := by
  refine ⟨safe g a t,?_⟩
  intro h
  obtain ⟨k,y⟩ := TrackAria.repeating g h
  obtain ⟨j,c⟩ := f (k+40*t)
  rw [show k+40*t+40*j=k+40*(t+j) by omega] at c
  have z := deliveryBound g.ongoing aux delay (k+40*(t+j))
  refine ⟨_,?_,(reports g.ongoing a _).mpr ⟨_,c,?_,rfl⟩⟩
  · omega
  exact Nat.le_trans (Nat.le_of_eq (y (t+j))) (by decide)

def input (p : Two.CM.Table) (s : Two.CM.State) :=
  Latch.Fixed.tape (Two.CM.program p) (Two.CM.start p s)

/-- Conditional CM2 result. No claim that a suitable effective
choice of auxiliary word produces Traffic for all inputs. -/
theorem cm2 (p : Two.CM.Table) (s : Two.CM.State) (aux : Word → Word)
    (h : Traffic Latch.Fixed.program ((install aux).row (input p s))
      (input p s).length (aux (input p s)).length keep delay)
    (f : Frequent keep) (t : Nat) :
    after ((install aux).row (input p s)) t ↔ Two.CM.Terminates p s :=
  (detects (Latch.Fixed.correct (Two.CM.program p) (Two.CM.start p s))
    (aux:=aux) h f t).trans ((Two.CM.correct p s).trans (Two.CM.partialRun p s))

end Rule30.TrackLyric.Sender
