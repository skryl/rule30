import Rule30.CopperGuardBobbinAlarm

/-!
A single effective encoding and one physical simulation orbit
for each word. Full parses include the final empty tape when
it exists. The Boolean alarm uses neither these parses nor a
launch counter.
-/
namespace Rule30.Copper.GuardBobbin
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word line tick takeOne)
open ForwardLoom.Bobbin (source X Y Logic.bit)
open ForwardLoom.Bobbin.Fifo
open Queue.Flare.Focus.Path (state live)
open Queue.Binary (age body)

open GuardThread (Rail)
open Queue.Binary (State Move parse)
open Queue.Tower.Sentry.Canal (wall)

def family (r : Nat → Rail) : Encoding where
  left := wall
  right := ⟨[false],by decide⟩
  start w := GuardCompact.floor (r w.length).lodge+1
  data w := (GuardCompact.encoding (r w.length).lodge).data (code w)

def encoding := family rig

theorem familyInstalled (r : Nat → Rail) (w : Word) :
    (family r).row w=(r w.length).row (code w) := rfl

theorem geometry (r : Nat → Rail) (w : Word) :
    -532≤(family r).start w ∧ (family r).start w≤ -40 ∧
    ((family r).data w).length=GuardCompact.patchSize (r w.length).lodge :=
  (GuardCompact.geometry (r w.length).lodge (code w)).2

def current (w : Word) := state source (code w)
def tape (w : Word) := line source (code w)
def Reads (w : Word) (i j : Nat) (v : Word) :=
  let c := board w
  parse c (rig w.length).socket.width (c.row (stamp w i)) j v=true

variable (w : Word)

theorem installed : encoding.row w=row w := familyInstalled rig w

theorem dimensions : -532≤encoding.start w ∧ encoding.start w≤ -40 ∧
    (encoding.data w).length=GuardCompact.patchSize (rig w.length).lodge :=
  geometry rig w

theorem widthRaw : (code w).length=5*N w.length+1 := by rw [code,width,length]

theorem physical (i : Nat) (j : Int) :
    (board w).row (stamp w i) j=run (row w) (tickAt w i)
      (j-(rig w.length).station+↑(tickAt w i)) :=
  (rig w.length).moved _ _ _

theorem loaded : Queue.Binary.Loaded (board w) source := (rig w.length).loaded _

theorem absolute (i : Nat) (h : live source (code w) i) :
    age 0 (code w)+stamp w i=age i (tape w i) := (rig w.length).absolute _ _ h

theorem earlier {i k : Nat} (h : live source (code w) k) (l : i<k) :
    tickAt w i<tickAt w k := (rig w.length).earlier _ h l

theorem parsed (i : Nat) (h : live source (code w) i) (j : Nat) (v : Word) :
    Reads w i j v ↔ i=j ∧ v=tape w i := by
  obtain ⟨_,a,b⟩ := Queue.Binary.reaches (c:=board w) rfl h
  exact Queue.Binary.parsed (board w) a b j v

theorem advance (i : Nat) (h : live source (code w) (i+1)) :
    let c := board w
    let t := stamp w i
    let z := current w i
    Queue.Binary.State c z t ∧ Reads w i i z.tape ∧
      ∃ k, 0<k ∧ (∀ d, Move c (Queue.Fast.shape source) (c.row t) d ↔ d=k) ∧
        t+k=stamp w (i+1) ∧ Queue.Binary.State c (CTS.next z) (t+k) :=
  (rig w.length).advance _ _ h

theorem early (i : Nat) (h : i≤finish (N w.length)) : live source (code w) i :=
  (ready w i).mpr (.inr h)

theorem full (i : Nat) (h : i≤finish (N w.length)) : Reads w i i (tape w i) :=
  (parsed w _ (early w _ h) _ _).mpr ⟨rfl,rfl⟩

theorem sent : tape w (S w.length)=printed (records (front w.length) (tail w.length) w) := by
  have u := printedAt (records (front w.length) (tail w.length) w)
  rw [extent,length] at u
  exact u

end Rule30.Copper.GuardBobbin
