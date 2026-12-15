import Rule30.CompassBellApertureSevenSoundPatch
import Rule30.WatchHeadCanalTideCode

/-! Apply the preparation to Tide. The phase, position, time
and western target are common to both active bodies.
Only the actual starting rank depends on the arrangement of letters. -/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Current
open Rotor.Front.Pair.Compass
open Queue.Flare
open SparseTag

def pair (p n : Nat) : Shell.Choice where
  ref := Tide.basis p n
  order := 28
  power := Tide.period
  k := Tide.address p n+1

def feed (xs : Bits) (n : Nat) (b : Bool) :=
  (pair xs.length n).mount (Tide.entry xs n b) (Tide.age xs n)
def physical (xs : Bits) (n : Nat) (b : Bool) := (feed xs n b).physical
def clock (xs : Bits) (n : Nat) (b : Bool) := (feed xs n b).clock
def port (xs : Bits) (n : Nat) := Shell.base (Tide.time xs n) 0+33
def date (xs : Bits) (n : Nat) := Shell.date (Tide.time xs n) 0

def paint (xs : Bits) (n e : Nat) :=
  (pair xs.length n).strip Tide.radius (Tide.enough xs n) e (Tide.age xs n)
def strip (w : Bits) := paint (Tide.flags w) (Tide.depth w) (Queue.launch 0 w)
def code := Shell.encode strip

variable (xs : Bits) (n : Nat) (b : Bool)

theorem loaded : (clock xs n b).Loaded SparseTag.program :=
  (pair xs.length n).loaded (Focus.agedLoaded _ _ (Focus.literal SparseTag.program))
    (Tide.entry xs n b) (Tide.age xs n)

theorem positioned :
    (clock xs n b).tap (Tide.address xs.length n+1)+↑(Tide.time xs n)=port xs n :=
  (feed xs n b).location

theorem entered : Shell.At (physical xs n b) (Tide.time xs n) 0 b :=
  (pair xs.length n).aim (e:=Tide.entry xs n b) (u:=Tide.age xs n) (Tide.phase xs n b)

theorem signal :
    let c := clock xs n b
    let i := c.tap (Tide.address xs.length n+1)
    c.row (Tide.age xs n) i=b ∧
    run (physical xs n b) (Tide.time xs n) (port xs n)=b := by
  have h := (entered xs n b).2
  refine ⟨?_,h⟩
  change run (physical xs n b) (Tide.time xs n)
      ((clock xs n b).tap (Tide.address xs.length n+1)+↑(Tide.time xs n))=_
  rw [positioned]
  exact h

theorem encoded : code.row (Tide.raw xs n b)=physical xs n b := by
  rw [code,Shell.encoded,strip,Tide.recover,Tide.scale];rfl

theorem footprint : (code.data (Tide.raw xs n b)).length=(paint xs n 0).width := by
  rw [code,Shell.width,strip,Tide.recover,Tide.scale];rfl

theorem common (i : Int) (h : i<port xs n) :
    run (physical xs n true) (Tide.time xs n) i=run (physical xs n false) (Tide.time xs n) i :=
  (pair xs.length n).common _ _ _ _ h

theorem precise (j : Nat) :
    let x := view (code.row (Tide.raw xs n b)) j
    if b=true then Break x (date xs n+1677*j) else Rings x := by
  rw [encoded]
  have h := Shell.across (entered xs n b) j
  cases b
  · exact Shell.silent h
  rw [show date xs n+1677*j=Shell.date (Tide.time xs n) (0+j) by unfold date Shell.date;omega]
  exact Shell.broken h

theorem verdict :
    let x := code.row (Tide.raw xs n b)
    (alarmBit.eventually x ↔ Reaches (CTS.initial SparseTag.program (Tide.raw xs n b))) ∧
    (Failed x ↔ b=true) := by
  rw [encoded,Tide.source]
  exact Shell.verdict (entered xs n b)

theorem inseparable {L : Bits → Prop} (d : Nat) (hd : 0<d)
    (h : ∀n,d∣n+1 → ∀b,L (Tide.raw xs n b) ↔
      alarmBit.eventually (code.row (Tide.raw xs n b))) :
    ¬Ring.Peak.Color.regular L := by
  apply Tide.nonregular xs d hd
  intro n l b
  exact (h n l b).trans ((verdict xs n b).1.trans (Tide.source xs n b))

end Rule30.Watched.Control.Seven.Edge.Sound.Current
