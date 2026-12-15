import Rule30.WatchHeadBeaconHeader

/-!
The first time one of three fixed sockets is high picks one of
two successive physical writes. The gate is read either near
the header or at the matching remote tap. The sockets select
an observation time. The active word determines the gate itself.
-/
namespace Rule30.HeadBeacon
open Rotor.Front.Pair.Compass.Pulse (Word)
open HeadRom (Deck read launch)
open HeadEmitter (Catalog deck signal source channel)
open Ruler (frame)
open Fanout (observe)
open Rotor.Front.Pair.Compass

def status (z : Word) (i t : Nat) := ((observe z t)[i]?).getD false
def key (z : Word) (b : Bool) := status z (z.length-1) (b.toNat+1)

def ready (x : Row) := x 0 || x 712 || x 713
def First (x : Row) (t : Nat) : Prop :=
  ready (frame x t)=true ∧ ∀ k<t,ready (frame x k)=false

def delay (x : Row) := (!ready x).toNat
def select (x : Row) (B : Nat) :=
  let t := delay x+1
  frame x t (pointer x B-3-2*↑t)
def readout (x : Row) (B : Nat) := channel (select x B) x

def row (z : Word) (d : Deck) (j : Nat) (w : Word) := live z d (launch j w)
def state (z : Word) (p : Catalog) (j : Nat) (w : Word) := row z (deck p) j w
def bank (z : Word) (p : Catalog) (j : Nat) (w : Word) := key z (signal p j w)
def output (z : Word) (p : Catalog) (j : Nat) (w : Word) :=
  HeadRom.emit (source p (bank z p j w)) j w

theorem statusAt (z : Word) (i t : Nat) (a : i<z.length) :
    status z i t=(observe z t)[i]'(by simpa using a) := by
  rw [status,List.getElem?_eq_getElem (by simpa using a)];rfl

theorem statusFlip (z : Word) (i s : Nat) (a : i<z.length) :
    status z i (s+2^i)=(!status z i s) := by
  rw [statusAt _ _ _ a,statusAt _ _ _ a,←input z (model z) _ i a,←input z (model z) s i a,
    show s+2^i+1=s+1+2^i by omega,flip _ _ _ _ a]

theorem observed (z : Word) (d : Deck) (s i : Nat) :
    read (live z d s) i=read (HeadRom.live d s) i := by
  rw [HeadRom.read,HeadRom.read,program _ _ _ _ (by unfold HeadRom.mark HeadRom.lane;omega),
    program _ _ _ _ (by unfold HeadRom.mark HeadRom.lane;omega)]

theorem initial (z : Word) (d : Deck) (s : Nat) :
    ready (live z d s)=(!read (live z d s) 0) := by
  have g : live z d s 0=false := by
    rw [program _ _ _ _ (by decide),HeadRom.live,(HeadRom.drive ..).1,decide_eq_false (by omega)]
  rw [ready,g,Bool.false_or,HeadRom.read,Bool.not_not]
  rfl

theorem raised (z : Word) (d : Deck) (s : Nat) :
    ready (frame (live z d s) 1)=true := by
  have g := parity (index z)
  have a : (period z*s)%2=0 := by rw [Nat.mul_mod,period,g,Nat.zero_mul]
  rw [ready,live,←Ruler.add,upper _ _ _ 0 (by decide),(HeadRom.drive ..).1,
    decide_eq_true (by omega),Bool.true_or,Bool.true_or]

theorem controlBit (z : Word) (p : Catalog) (j : Nat) (w : Word) :
    read (state z p j w) 0=signal p j w := by
  rw [state,row,observed]
  change read (HeadRom.row (deck p) j w) 0=_
  rw [HeadRom.parallel _ _ _ _ (by unfold deck;dsimp;omega)]
  rfl

theorem timing (z : Word) (p : Catalog) (j : Nat) (w : Word) :
    delay (state z p j w)=(signal p j w).toNat := by
  rw [delay,←controlBit z,state,row,initial,Bool.not_not]

theorem first (z : Word) (d : Deck) (s t : Nat) :
    First (live z d s) t ↔ t=delay (live z d s) := by
  rw [First,delay]
  constructor
  · rintro ⟨e,h⟩
    cases t with
    | zero => rw [Ruler.origin] at e; rw [e];rfl
    | succ t =>
      have g := h 0 (by omega)
      rw [Ruler.origin] at g
      rw [g,show (!false).toNat=1 by decide]
      by_cases a : t=0
      · omega
      have b := h 1 (by omega)
      rw [raised] at b;contradiction
  intro h
  rw [h]
  cases u : ready (live z d s) with
  | true => exact ⟨by simpa only [show (!true).toNat=0 by decide,Ruler.origin] using u,
      fun k a => False.elim (Nat.not_lt_zero k a)⟩
  | false =>
    refine ⟨raised ..,?_⟩
    intro k a
    change k<1 at a
    rwa [show k=0 by omega,Ruler.origin]

theorem picked (z : Word) (p : Catalog) (j : Nat) (w : Word) (a : 0<z.length)
    {B : Nat} (h : Span.covers (state z p j w) B) :
    select (state z p j w) B=bank z p j w := by
  rw [select,timing,bank,key,statusAt _ _ _ (by omega)]
  dsimp only
  rw [state,row,port _ _ _ _ _ h a,out,duplicate _ _ _ _ _ (by omega) (by cases signal p j w <;> decide)]

theorem distant (z : Word) (d : Deck) (s : Nat) (a : 0<z.length)
    {B : Nat} (h : Span.covers (live z d s) B) :
    let x := live z d s
    let t := delay x
    select x B=frame x (t+1) (target z (period z*s+t+1) (z.length-1)) := by
  dsimp only [select]
  rw [port _ _ _ _ _ h a,mirrored _ _ _ _ _ (by omega) (by unfold delay;cases ready (live z d s) <;> decide)]
  congr 1
  unfold target cell tip
  omega

end Rule30.HeadBeacon
