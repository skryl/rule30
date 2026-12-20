import Rule30.TrackSpoolSpindleWatchEcho

/-!
An arbitrary number of autonomous X visits precedes the full fixed
eight-rule controller command. Only the drive letter of each real
lane depends on that initial word. Halting equivalence is the theorem
for the source machine. The Rule 30 result covers a finite prefix.
-/
namespace Rule30.TrackSpool.Spindle.Watch
open HiddenTile.Ivy.Fifo (Word)
open Pass (depth)
open DoubleRelay.Bobbin
open Reel (Mask echo middle)
open Ruler (frame)
set_option maxHeartbeats 6000000
set_option maxRecDepth 5000

def drive (w : Word) (k : Nat) := w.map (pilot k)
def seed (P w : Word) (k : Nat) (f : Mask) :=
  bank P (depth w) k (echo P (depth w) f) (drive w k)
def gap (P : Word) (k : Nat) := P.length+1+(2*elapsed k+38)/39

theorem literal (w : Word) (k : Nat) : inputWord k (drive w k)=w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    change value k (pilot k b)::inputWord k (drive w k)=b::w
    rw [period,ih]

theorem installed (P w : Word) (k : Nat) (f : Mask) :
    Reel.Bank (frame (seed P w k f) (elapsed k)) P (depth w) (echo P (depth w) f) w (gap P k) := by
  have h := fired P (depth w) k (echo P (depth w) f) (drive w k)
  rw [literal] at h
  exact h

variable {α : Type}

theorem command (a : Track.Alphabet α) (c : Track.Controller α)
    {w : List α} {u : Word} (k : Nat) (f : Mask)
    (ne : ∀x b,c.kind x≠.halt → c.output b x≠[])
    (ready : Track.Ready c w) (loaded : a.Represents c w u) :
    let P := a.program c
    let x := frame (seed P u k f) (elapsed k)
    let m := middle P x (depth u) (gap P k) u.length
    let v := Switch.Command.unpack m.tape
    m=Switch.source P v ∧
      (if Track.kind c w = .halt then ∃n,v=List.replicate n false
       else a.Represents c (Track.step c w) v) ∧
      (nextWrite P x (depth u) (gap P k) u.length).tape=v.flatMap output ∧
      (∀i,i≤Reel.limit u → observe P x (depth u) (gap P k) u.length i=
        iterateSource CTS.next (Switch.source P u) (Code.elapsed (Switch.source P u) i)) := by
  obtain ⟨r,l,q⟩ := a.simulate c ne ready loaded
  let P := a.program c
  let x := frame (seed P u k f) (elapsed k)
  have h := installed P u k f
  have t : middle P x (depth u) (gap P k) u.length=Switch.source P (Track.Select P u r) :=
    h.selected l
  have e := reread h
  rw [selected h l] at e
  dsimp only
  rw [t,show (Switch.source P (Track.Select P u r)).tape=
    Weave.input (Track.Select P u r) from rfl,Switch.Command.recover]
  exact ⟨rfl,q,e,fun _ g => through h l g⟩

theorem fixed (x k : Nat) (f : Mask) :
    let w := Switch.Universal.word x
    let y := frame (seed Track.Fixed.P w k f) (elapsed k)
    ∀i,i≤Reel.limit w → observe Track.Fixed.P y (depth w) (gap Track.Fixed.P k) w.length i=
      actual w i := by
  let a := Weave.Counter.Small.symbols DoubleRelay.Bobbin.Universal.size
  let p := DoubleRelay.Bobbin.Universal.program
  let s := Track.Fixed.start x
  have l := Weave.Counter.Small.present s
  have g : Track.Ready (Weave.Counter.Small.machine p) (Weave.Counter.Small.input s) :=
    (Weave.Counter.Small.correct p s).1 0 l
  exact (command a (Weave.Counter.Small.machine p) k f (Weave.Counter.Small.nonempty p)
    g (a.represents _ l)).2.2.2

theorem fixedInput {m : Nat} (p : Fin m → Two.Instr (Fin m)) (s : Two.Config (Fin m))
    (k : Nat) (f : Mask) :
    let x := DoubleRelay.Bobbin.Universal.number p s
    let w := Switch.Universal.word x
    let c := CTS.initial Track.Fixed.source (Track.Fixed.input p s)
    let y := frame (seed Track.Fixed.P w k f) (elapsed k)
    (∀i,i≤Reel.limit w →
      observe Track.Fixed.P y (depth w) (gap Track.Fixed.P k) w.length i=
        iterateSource CTS.next c (Code.elapsed c i)) ∧
    (Halts CTS.next CTS.halted c ↔ Halts (Two.step p) (Two.stopped p) s) :=
  ⟨fixed _ _ f,Track.Fixed.correct p s⟩

end Rule30.TrackSpool.Spindle.Watch
