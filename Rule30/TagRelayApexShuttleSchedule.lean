import Rule30.TagRelayApexShuttleLoader

/-! Any stream of pin tables has the same literal phase-5 detector.
This applies through every loader call as well as every FIFO pop. -/
namespace Rule30.TagRelay.Apex.Pin.Shuttle.Load
open HiddenTile.Holly.Home.Sixteen (Nibble Ready)
open Serial (Edits)
set_option Elab.async false

abbrev Schedule := Nat → Table
def commands (p : Schedule) : Stream.Program := fun n => Pin.command (p n)
def Prepared (p : Schedule) (x : Row) (i : Nibble) := Ready x (Stream.tape (commands p) 0) i

def state (p : Schedule) (i : Nibble) (e : Edits) : Nat → Nibble
  | 0 => i
  | n+1 =>
    let j := state p i e n
    choose (p n) (arrive j ((e n).getD (sense j)))

def position (p : Schedule) (i : Nibble) := state p i Serial.quiet

variable {p : Schedule} {x : Row} {i : Nibble}

theorem step (p : Schedule) (i : Nibble) (n : Nat) :
    position p i (n+1)=act (p n) (position p i n) := rfl

theorem resume (g : Prepared p x i) (e : Edits) (n : Nat) :
    Ready (Serial.frame x e n) (Stream.tape (commands p) n) (state p i e n) := by
  induction n with
  | zero => exact g
  | succ n ih =>
    have a : Ready (Serial.frame x e n) (drive (p n) (Stream.tape (commands p) (n+1)))
        (state p i e n) :=
      ⟨ih.base.trans (Stream.installed (commands p) n),ih.word⟩
    have u : Serial.read (Serial.frame x e n)=sense (state p i e n) := Pin.generated a
    rw [Serial.frame,Serial.applyAt,u]
    exact Pin.selected a ((e n).getD (sense (state p i e n)))

theorem installed (g : Prepared p x i) : Register.Installed x (state p i) := by
  intro e n
  have h := resume g e n
  exact ⟨p n,Stream.tape (commands p) (n+1),
    h.base.trans (Stream.installed (commands p) n),h.word⟩

theorem observe (g : Prepared p x i) (n : Nat) :
    Spool.read (run x (541959*n))=position p i n := by
  rw [←Serial.raw]
  exact Spool.read_phase (resume g Serial.quiet n)

theorem signal (g : Prepared p x i) (n : Nat) :
    run x (541959*n+440031) 42512=sense (position p i n) := by
  obtain ⟨f,y,h⟩ := installed g Serial.quiet n
  rw [run_add,←Serial.raw]
  exact Pin.generated h

theorem detect (g : Prepared p x i) (t : Nat) :
    Stamp.detector.fires (run x t) ↔ ∃n,t=541959*n ∧ position p i n=5 := by
  rw [←Lamp.raw,Register.detect (installed g)]
  rfl

end Rule30.TagRelay.Apex.Pin.Shuttle.Load
