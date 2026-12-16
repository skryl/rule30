import Rule30.TagRelayApexShuttleCode

/-! A stationary physical FIFO of one positions for Bobbin. A crossing
bit controls which residue is dequeued at a writable head. The following
queue and write phase are recovered from the physical station, and an
unclocked detector reports exactly when there are no ones left. -/
namespace Rule30.TagRelay.Apex.Pin.Shuttle
open ForwardLoom.Bobbin
open Fifo (State pop)
open HiddenTile.Holly.Home.Sixteen (Nibble Ready placed)
open Serial (Edits)
open Retry (sent delivered)
set_option Elab.async false

def state (i : Nibble) (e : Edits) : Nat → Nibble
  | 0 => i
  | n+1 =>
    let j := state i e n
    advance (slot n) j ((e n).getD (sense j))

def position (i : Nibble) (e : Edits) (n : Nat) := fifo (slot n) (state i e n)
def input (i : Nibble) := Stream.input program i
def Prepared (x : Row) (i : Nibble) := Ready x (Stream.tape program 0) i ∧ used 0 i=true
def inspect (x : Row) (e : Edits) (n : Nat) := fifo (slot n) (Spool.read (Serial.frame x e n))
def Legal (i : Nibble) (e : Edits) :=
  ∀n,enabled (position i e n)=true ∨ e n=none
def Valid (i : Nibble) (e : Edits) (n : Nat) := used (slot n) (state i e n)=true

variable {x : Row} {i : Nibble} {e : Edits} {n : Nat}

theorem prepared (h : used 0 i=true) : Prepared (input i) i := ⟨placed _ _,h⟩

theorem resume (g : Prepared x i) (e : Edits) (n : Nat) :
    Ready (Serial.frame x e n) (Stream.tape program n) (state i e n) := by
  induction n with
  | zero => exact g.1
  | succ n ih =>
    have a : Ready (Serial.frame x e n)
        (drive (table (slot n)) (Stream.tape program (n+1))) (state i e n) :=
      ⟨ih.base.trans (Stream.installed program n),ih.word⟩
    have u : Serial.read (Serial.frame x e n)=sense (state i e n) := Pin.generated a
    rw [Serial.frame,Serial.applyAt,u]
    have q := Pin.selected a ((e n).getD (sense (state i e n)))
    rw [selected] at q
    exact q

theorem powered (g : Prepared x i) (e : Edits) (n : Nat) :
    Ready (Serial.frame x e n)
      (drive (table (slot n)) (Stream.tape program (n+1))) (state i e n) :=
  let h := resume g e n
  ⟨h.base.trans (Stream.installed program n),h.word⟩

theorem quiet (i : Nibble) : Legal i Serial.quiet := fun _ => Or.inr rfl

theorem installed (g : Prepared x i) : Register.Installed x (state i) :=
  fun e n => ⟨_,_,powered g e n⟩

theorem inspect_eq (g : Prepared x i) (e : Edits) (n : Nat) :
    inspect x e n=position i e n := by
  rw [inspect,Spool.read_phase (resume g e n)]
  rfl

theorem next_step (h : Valid i e n)
    (a : enabled (position i e n)=true ∨ e n=none) :
    Valid i e (n+1) ∧ position i e (n+1)=
      execute (slot n) (position i e n) ((e n).getD (sense (state i e n))) := by
  rw [Valid,position,next_slot]
  apply closed _ _ _ h
  rcases a with l|l
  · exact Or.inl l
  exact Or.inr (by rw [l];rfl)

theorem valid (a : used 0 i=true) (l : Legal i e) (n : Nat) : Valid i e n := by
  induction n with
  | zero => exact a
  | succ n ih => exact (next_step ih (l n)).1

theorem unedited (h : Valid i e n) (z : e n=none) :
    Valid i e (n+1) ∧ position i e (n+1)=pop (position i e n) := by
  obtain ⟨a,b⟩ := next_step h (Or.inr z)
  refine ⟨a,?_⟩
  rw [b,z]
  change pop (select _ (fifo _ _) (sense _))=_
  rw [served _ _ h]
  rfl

theorem ordinary (a : used 0 i=true) (n : Nat) :
    position i Serial.quiet n=pops (fifo 0 i) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [(unedited (valid a (quiet i) n) rfl).2,ih,pops]

theorem signal (g : Prepared x i) (e : Edits) (n : Nat) :
    sent x e n=sense (state i e n) := by
  rw [sent,Serial.read,Pin.generated (powered g e n)]

theorem head (g : Prepared x i) (l : Legal i e)
    (h : enabled (inspect x e n)=true) :
    sent x e n=decide ((inspect x e n).ones.head?=some 1) := by
  rw [inspect_eq g] at h
  rw [signal g,inspect_eq g]
  exact raw _ _ (valid g.2 l n) h

theorem decision (g : Prepared x i) (l : Legal i e) (n : Nat) :
    inspect x e (n+1)=
      execute (slot n) (inspect x e n) (Lamp.trace x e (Retry.tick n) 42512) := by
  rw [Lamp.sample,Spool.selected_value,signal g,inspect_eq g,inspect_eq g]
  exact (next_step (valid g.2 l n) (l n)).2

theorem observe (g : Prepared x i) (n : Nat) :
    fifo (slot n) (Spool.read (run x (541959*n)))=pops (fifo 0 i) n := by
  rw [←ordinary g.2,←inspect_eq g,inspect,Serial.raw]

theorem alarm (g : Prepared x i) (l : Legal i e) (t : Nat) :
    Stamp.detector.fires (Lamp.trace x e t) ↔
      ∃n,t=541959*n ∧ (position i e n).ones=[] := by
  rw [Register.detect (installed g)]
  exact exists_congr fun n => and_congr_right fun _ => empty_iff _ _ (valid g.2 l n)

theorem all_ticks (g : Prepared x i) (t : Nat) :
    Stamp.detector.fires (run x t) ↔ ∃n,t=541959*n ∧ (pops (fifo 0 i) n).ones=[] := by
  rw [←Lamp.raw,alarm g (quiet _)]
  simp only [ordinary g.2]

end Rule30.TagRelay.Apex.Pin.Shuttle
