import Rule30.WatchVaultRead

/-!
An arbitrary finite list can release its stored value to another
two-register program and a stationary accumulator. Choosing both
continuations empty tests the stored bit directly.
-/
namespace Rule30.Watched.Control.Motion.Vault

open Store FeedRail
open Twelve.Guard (deadline)

def liftNumber (b : Bool) : Duet.State := if b then 1 else 0
def release := select true ++ (Duet.packet .cycle ++ Duet.packet .turn)
def finish (cs : List Cmd) (fs : List Duet.Map) :=
  program cs ++ (release ++ Duet.text fs)
def readout (cs : List Cmd) (fs : List Duet.Map) (x : Nat) (ops : List Instruction) :=
  full (finish cs fs) x ops
def arrival (cs : List Cmd) (fs : List Duet.Map) :=
  deadline (duration cs+634+Duet.duration fs)

theorem released {x : Nat} {s : Slot} (h : s.pattern.has x) :
    legal release x=true ∧
      Duet.Holds (result release x) (liftNumber s.bit) := by
  obtain ⟨a,b,_⟩ := s.transfer true h
  obtain ⟨c,d⟩ := Duet.correct b .cycle
  obtain ⟨e,f⟩ := Duet.correct d .turn
  obtain ⟨_,_,_,g,i⟩ := join (select true) (Duet.packet .cycle ++ Duet.packet .turn)
    (fun _ => false) x
  obtain ⟨_,_,_,j,k⟩ := join (Duet.packet .cycle) (Duet.packet .turn) (fun _ => false)
    (result (select true) x)
  have t : Duet.act .turn (Duet.act .cycle (answer (s.load true).bit))=liftNumber s.bit := by
    rw [Slot.load_bit,Bool.and_true]
    cases s.bit <;> decide
  rw [release,g,i,j,k,a,c,e,←t]
  exact ⟨rfl,f⟩

theorem spent (cs : List Cmd) (fs : List Duet.Map) :
    time (finish cs fs)=duration cs+634+Duet.duration fs := by
  have r : time release=634 := by decide +kernel
  rw [finish,(plus _ _).2,(plus _ _).2,r,duration,Duet.duration,Nat.add_assoc]

theorem handoff {x : Nat} {s : Slot} (h : s.pattern.has x) (cs : List Cmd) (fs : List Duet.Map) :
    legal (finish cs fs) x=true ∧
    Duet.Holds (result (finish cs fs) x) (Duet.compute fs (liftNumber (compute cs s).bit)) := by
  obtain ⟨a,b⟩ := execute cs s h
  obtain ⟨c,d⟩ := released b
  obtain ⟨e,f⟩ := Duet.run_ok d fs
  obtain ⟨_,_,_,i,j⟩ := join (program cs) (release ++ Duet.text fs) (fun _ => false) x
  obtain ⟨_,_,_,k,l⟩ := join release (Duet.text fs) (fun _ => false) (result (program cs) x)
  rw [finish,i,j,k,l,a,c,e]
  exact ⟨rfl,f⟩

theorem schedule {x : Nat} {s : Slot} (h : s.pattern.has x) (cs : List Cmd)
    (fs : List Duet.Map) (ops : List Instruction) :
    match verdict ops (Duet.first (Duet.compute fs (liftNumber (compute cs s).bit))) with
    | none => ¬alarm.eventually (readout cs fs x ops)
    | some i => First (readout cs fs x ops) (arrival cs fs+(100*i+1)) := by
  obtain ⟨a,b⟩ := handoff h cs fs
  have k := Motion.schedule a b.tag ops
  rw [spent] at k
  exact k

theorem accepts {x : Nat} {s : Slot} (h : s.pattern.has x) (cs : List Cmd) :
    if (compute cs s).bit then First (readout cs [] x []) (arrival cs []+1)
    else ¬alarm.eventually (readout cs [] x []) := by
  have a := schedule h cs [] []
  cases e : (compute cs s).bit <;> rw [e] at a <;> exact a

theorem programmed (cs : Code (List Cmd)) (fs : Code (List Duet.Map)) (x : Code Nat)
    (ops : Code (List Instruction)) (w : List Bool) :
    let m := fun v => finish (cs v) (fs v)
    let n := fun v => origin (m v)
    let c := fun v => driver (m v) (ops v)
    let a := fun v => extent (m v) (ops v)
    (FeedRail.encoding n a c x).row w=readout (cs w) (fs w) (x w) (ops w) := by
  apply Motion.programmed
  rw [spent]
  have h := (bounded (cs w)).2.1
  have g := (Duet.lengths (fs w)).2.2.2
  omega

end Rule30.Watched.Control.Motion.Vault
