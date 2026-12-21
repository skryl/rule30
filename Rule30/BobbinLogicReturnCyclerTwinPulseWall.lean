import Rule30.BobbinLogicReturnCyclerTwinPulseFirst

/-! Two persistent boundaries forced by an input that never changes
the rear phase. All remaining freedom lies in a finite middle word. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Pulse
open Action (act below rep)
open Drift (Sends)
set_option Elab.async false

def path : Tape := [1,2,1,2,1,3,1,4,1,4]
def west : Tape := [4,0,4,0,1,0,1]
def inlet : Tape := [1,0,0,0,0,0,0,0,0,0]
def east : Tape := [3,4]

def inside (n : Nat) := below (rep unit n) path

def wall (v : Tape) : Prop := ∀t,act v (rep [1,0] t)=rep [0,0] t

theorem blocks (t : Nat) : drive (10+2*(t+1))=drive (10+2*t)++[1,1] := by
  rw [show 10+2*(t+1)=10+2*t+2 by omega]
  exact List.replicate_append_replicate.symm

theorem left (t : Nat) :
    Sends (drive (10+2*t)) unit (path++rep [1,0] t) west := by
  induction t with
  | zero => apply Reel.sound;decide +kernel
  | succ t ih =>
    have f : Sends [1,1] west [1,0] west := by apply Reel.sound;decide +kernel
    rw [blocks,rep.back,←List.append_assoc]
    exact ih.thenRun f

theorem right (t : Nat) :
    Sends (inlet++rep [0,0] t) unit (drive (10+2*t)) east := by
  induction t with
  | zero => apply Reel.sound;decide +kernel
  | succ t ih =>
    have f : Sends [0,0] east [1,1] east := by apply Reel.sound;decide +kernel
    rw [blocks,rep.back,←List.append_assoc]
    exact ih.thenRun f

theorem cancel {u a b : Tape} : act u a=act u b ↔ a=b := by
  constructor
  · intro e
    have l := congrArg List.length e
    rw [Action.length,Action.length] at l
    have h := (Action.inverse u a _ l).1
    have j := (Action.inverse u b _ rfl).1
    rw [Action.append,e,←Action.append,j] at h
    exact h.symm
  rintro rfl
  rfl

theorem split (n t : Nat) :
    quiet (n+2) (10+2*t) ↔
    act (rep unit n) path=inlet ∧ act (inside n) (rep [1,0] t)=rep [0,0] t := by
  have d : rep unit (n+2)=unit++rep unit n++unit := by
    rw [rep.back]
    rfl
  rw [quiet,d,Action.append,Action.append,(left t).1]
  rw [←(right t).1]
  rw [cancel,Action.extend]
  constructor
  · intro h
    have l : (act (rep unit n) path).length=inlet.length := by rw [Action.length];rfl
    have j := List.append_inj_left h l
    rw [j,List.append_cancel_left_eq] at h
    exact ⟨j,h⟩
  rintro ⟨a,b⟩
  rw [a,←inside,b]

theorem earlierQuiet {n i j : Nat} (h : quiet n j) (a : i≤j) : quiet n i := by
  induction a with
  | refl => exact h
  | step _ ih => exact ih ((advance ..).mp h).1

theorem condition :
    detects ↔ ∀n,act (rep unit n) path=inlet → ¬wall (inside n) := by
  constructor
  · intro h n g b
    obtain ⟨t,j⟩ := h (n+2) (by omega)
    exact j (earlierQuiet ((split n t).mpr ⟨g,b t⟩) (by omega))
  intro h n a
  match n with
  | 0 => omega
  | 1 => exact ⟨2,by unfold quiet;decide +kernel⟩
  | n+2 =>
    apply Classical.byContradiction
    intro e
    have q (t : Nat) : quiet (n+2) t := Classical.byContradiction fun v => e ⟨t,v⟩
    exact h n ((split n 0).mp (q _)).1 fun t => ((split n t).mp (q _)).2

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Pulse
