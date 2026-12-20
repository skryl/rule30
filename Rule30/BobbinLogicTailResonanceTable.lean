import Rule30.BobbinLogicTailResonanceChoice

/-! A two-input branch with no host choice of the successor.
The left count selects the offset at which to test the right count.
All four target tapes are independently programmable. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Resonance.Memory.Port
open Subst
open Mirror.Latch (writeState state)
open Rotate (Later)
open HiddenTile.Ivy.Fifo (Word line)
set_option Elab.async false
set_option maxHeartbeats 600000

theorem fromResult (f : Bool → Bool → Tape) (d : Bool → Nat) (b : Bool) (n : Nat) :
    Later (Memory.result (reader f d) b n) (drive (f b) (d b+n)) := by
  have nz : (Memory.result (reader f d) b n).ones≠[] := by
    have h : List.replicate ((2:Digit)-cursor b).val (3:Digit)≠[] := by
      cases b <;> decide +kernel
    intro z
    have a := (List.append_eq_nil_iff.mp z).1
    exact h (List.append_eq_nil_iff.mp a).2
  have a : turns (Memory.result (reader f d) b n) 1=
      ⟨2,prepare++(Ramp.block (f b)++Action.rep [3] (d b+n))⟩ := by
    change send (cursor b) (writeState (cursor b) (test (f b) (d b))++data n)=_
    rw [send.append,state,output]
    change State.mk 2 ((prepare++(Ramp.block (f b)++Action.rep [3] (d b)))++Action.rep [3] n)=_
    rw [List.append_assoc,List.append_assoc,Action.rep.add]
  rw [drive,←List.append_assoc]
  exact Rotate.after nz (by decide) a (state 2 ⟨4,Launch.trigger⟩)

theorem release (f : Bool → Bool → Tape) (d : Nat) (e : Bool → Nat)
    (n m : Nat) (i j : Bool) (a : (d+n)%5=Ramp.label i) (b : (e i+m)%5=Ramp.label j) :
    Later (load (reader f e) [] d false n m) ⟨0,f i j⟩ := by
  apply ((readOther (reader f e) [] d n m i a).trans (fromResult f e i m)).trans
  intro w t h
  have nz : (drive (f i) (e i+m)).ones≠[] := by
    have z : Launch.trigger≠[] := by decide +kernel
    simp [drive,z]
  obtain ⟨s,p,r⟩ := Rotate.strict h nz
    (show 0<Launch.delay j by unfold Launch.delay;omega)
  exact ⟨s,p,r.trans (reduced _ _ _ b)⟩

theorem terminal (w : Word) (t : Nat) :
    (∃u,line source w u=[]) ↔ drains (read w t) := by
  constructor
  · rintro ⟨u,h⟩
    apply Classical.byContradiction
    intro no
    have far (k : Nat) : ∃s,k≤s ∧ read w s=turns (read w t) k := by
      induction k with
      | zero => exact ⟨t,Nat.zero_le _,rfl⟩
      | succ k ih =>
        obtain ⟨s,a,b⟩ := ih
        have nz : (turns (read w t) k).ones≠[] := fun z=>no ⟨k,z⟩
        obtain ⟨r,c,e⟩ := Rotate.strict b nz (Nat.succ_pos 0)
        exact ⟨r,by omega,e⟩
    obtain ⟨s,a,b⟩ := far u
    apply no
    exact ⟨u,by rw [←b]; exact Rotate.silent a h⟩
  rintro ⟨n,h⟩
  obtain ⟨s,_,a⟩ := Rotate.turnsAt (w:=w) (t:=t) rfl n
  refine ⟨_,(produced w s).trans ?_⟩
  rw [a,h]
  rfl

def call (v : Bool → Bool → Word) (d : Nat) (e : Bool → Nat) (n m : Nat) :=
  input (chooser (reader (fun i j => writeState 0 (scan 0 (v i j))) e) [] d)
    false adapter n m

theorem chosen (v : Bool → Bool → Word) (d : Nat) (e : Bool → Nat)
    (n m : Nat) (i j : Bool) (a : (d+n)%5=Ramp.label i) (b : (e i+m)%5=Ramp.label j) :
    ∃t,read (call v d e n m) t=scan 0 (v i j) := by
  obtain ⟨t,_,h⟩ := release (fun u z => writeState 0 (scan 0 (v u z))) d e n m i j a b
    (call v d e n m) 0 rfl
  exact ⟨_,(generation _ t).trans ((congrArg turn h).trans (state 0 _))⟩

theorem halt (v : Bool → Bool → Word) (d : Nat) (e : Bool → Nat)
    (n m : Nat) (i j : Bool) (a : (d+n)%5=Ramp.label i) (b : (e i+m)%5=Ramp.label j) :
    (∃t,line source (call v d e n m) t=[]) ↔ ∃t,line source (v i j) t=[] := by
  obtain ⟨t,h⟩ := chosen v d e n m i j a b
  rw [terminal _ t,h,Fifo.halt]

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Resonance.Memory.Port
