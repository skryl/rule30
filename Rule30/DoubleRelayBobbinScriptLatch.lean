import Rule30.DoubleRelayBobbinScriptLatchInstall
import Rule30.DoubleRelayBobbinScriptSource

/-! One fixed eight-appendant system. Its tape never empties. The moving contact reader emits infinitely many distinct pulses exactly on the halting branch, and no pulse on the nonhalting branch. -/
namespace Rule30.DoubleRelay.Bobbin.Script.Latch
open Track (Kind Controller Ready kind count sweep entry)
open Weave.Counter (Safe Move)
open Deck (Cell Item)
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

def payload := Install.payload alphabet program
def source := Install.source alphabet program
def encoding := Install.encoding alphabet program
def depth := Install.depth alphabet program

theorem eight : source.size=8 := rfl

theorem rules : List.ofFn source.rules=Track.Shape.appendants payload := rfl

theorem blank : encoding.left.bits=[false] ∧ encoding.right.bits=[false] := ⟨rfl,rfl⟩

theorem height : alphabet.h=11 := by
  have h : Nat.log2 (3*486+2)=10 := by
    have a : 10 ≤ Nat.log2 (3*486+2) := (Nat.le_log2 (by decide)).mpr (by decide)
    have b : Nat.log2 (3*486+2) < 11 := (Nat.log2_lt (by decide)).mpr (by decide)
    omega
  rw [Track.Alphabet.h,letters,h]

variable {m : Nat} (p : Table m) (s : State m)

def seed := Install.seed alphabet program (initial p s)
def board := encoding.row (seed p s)

theorem perpetual :
    ¬Halts CTS.next CTS.halted (CTS.initial source (seed p s)) :=
  Install.perpetual alphabet program (initial p s)

theorem openings (n : Nat) : ∃t,Track.Contact.Open 8 depth (board p s) n t :=
  Install.openings alphabet program (initial p s) n

theorem commands :
    let x := CTS.initial source (seed p s)
    let h := Halts (Two.step p) (Two.stopped p) s
    ((∃t,0<(watch 11 x init t).2.hits) ↔ h) ∧ (Accumulates 11 x init ↔ h) := by
  have a := Install.commands alphabet program (initial p s)
  rw [height] at a
  exact ⟨a.1.trans (Script.correct p s),a.2.trans (Script.correct p s)⟩

theorem moving :
    (∃n t,Ring 11 8 depth (board p s) n t) ↔ Halts (Two.step p) (Two.stopped p) s := by
  have a := (Install.moving alphabet program (initial p s)).1
  rw [height] at a
  exact a.trans (Script.correct p s)

theorem recurring :
    Often 11 8 depth (board p s) ↔ Halts (Two.step p) (Two.stopped p) s := by
  have a := (Install.moving alphabet program (initial p s)).2
  rw [height] at a
  exact a.trans (Script.correct p s)

theorem inhibited (l : ¬Halts (Two.step p) (Two.stopped p) s) (n t : Nat) :
    ¬Ring 11 8 depth (board p s) n t :=
  fun e => l ((moving p s).mp ⟨n,t,e⟩)

theorem pulses (e : Halts (Two.step p) (Two.stopped p) s) (T : Nat) :
    ∃n t,T<Track.Contact.date depth (board p s) n t ∧
      Ring 11 8 depth (board p s) n t ∧
      run (board p s) (Track.Contact.date depth (board p s) n t)
        (Track.Contact.site depth (board p s) n t)=false := by
  obtain ⟨n,t,d,r⟩ := (recurring p s).mpr e T
  exact ⟨n,t,d,r,fresh r⟩

end Rule30.DoubleRelay.Bobbin.Script.Latch
