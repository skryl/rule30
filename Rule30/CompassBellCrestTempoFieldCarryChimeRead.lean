import Rule30.CompassBellCrestTempoFieldCarryChimeMatch

/-! The exact two Queue contacts, reply bit and phase of every
occupied reply are intrinsic. For a zero reply the local
decoder identifies the phase class modulo two lane offsets. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Chime
open Pulse (Word)
open Recur
open Recur.Tag (z data pad tail piece guide fill input stage first second begin block bias phase reg blocks)

theorem loaded (w : Word) : Loaded (menu w) 0 (seed w) ∧ seed w 0=false := activated _ _

theorem raw (w : Word) (k : Nat) :
    let x := seed w
    let u := run x (period*k+1100)
    let v := run x (reply x k)
    let a := current w k
    let b := menu w k
    Contacts u (-1100) a b ∧ u (-1063)=(!a) ∧
    v (-1067+↑(delay a))=b ∧ v (-1072)=a ∧ v (-1071)=(!b) ∧ mark x k=(a&&b) := by
  have p := (loaded w).1.facts k
  rw [(loaded w).2] at p
  exact p


def firstRead (x : Row) := !x (-1063)
def replyRead (x : Row) := (x (-1072), !x (-1071))

theorem interpreted (w : Word) (k : Nat) :
    let s := go (start w) (date w k)
    let t := go (start w) (date w k+1)
    let a := firstRead (run (seed w) (period*k+1100))
    let b := replyRead (run (seed w) (reply (seed w) k))
    s.tape.head?=some a ∧ b.1=a ∧ t.tape.head?=some b.2 ∧
    s.phase.val/8=(Tag.phase a)/8 ∧ t.phase.val=s.phase.val+1 ∧
    (b.2=true → s.phase.val=Tag.phase a ∧ t.phase.val=Tag.phase a+1) := by
  obtain ⟨_,a,_,b,c,_⟩ := raw w k
  obtain ⟨s,t,u,v⟩ := consecutive w k
  dsimp only [firstRead,replyRead]
  rw [a,b,c,Bool.not_not,Bool.not_not,s,t,u,v]
  refine ⟨rfl,rfl,rfl,?_,rfl,fun h => ?_⟩
  · cases current w k <;> simp [basePhase,Tag.phase,bias] <;> omega
  rw [basePhase,lane w k h]
  exact ⟨rfl,rfl⟩

theorem every (w : Word) (i : Nat) (l : begin w≤i)
    (h : (go (start w) i).tape.head?=some true) :
    ∃k,(i=date w k ∧ firstRead (run (seed w) (period*k+1100))=true) ∨
      (i=date w k+1 ∧ Tag.replyRead (run (seed w) (reply (seed w) k))=
        ((go (start w) i).phase.val,some true)) := by
  obtain ⟨k,rfl|e⟩ := occupied w i l h
  · exact ⟨k,Or.inl ⟨rfl,Option.some.inj ((interpreted w k).1.symm.trans h)⟩⟩
  subst i
  obtain ⟨_,_,_,a,b,_⟩ := raw w k
  have h' := (consecutive w k)
  have q := Option.some.inj (h'.2.2.2.symm.trans h)
  exact ⟨k,Or.inr ⟨rfl,by
    rw [Tag.replyRead,a,b,Bool.not_not,q,h'.2.2.1,basePhase,lane w k q]⟩⟩

theorem periodMenu (w : Word) (j : Nat) (l : w.length≤j) : menu w (j+3)=menu w j := by
  rw [tailMenu w j l,tailMenu w _ (by omega),tick,tick,show (j+3-w.length)%3=(j-w.length)%3 by omega]

theorem exterior (w : Word) :
    Rotor.Front.Pulse.eventuallyRepeats (seed w) ∧ ∀i>1,seed w i=false := by
  constructor
  · exact Recur.periodic (menu w) false (n:=w.length) (k:=3) (by decide) (periodMenu w)
  intro i g
  simp [seed,Recur.initial,Two.Feedback.Five.Guarded.seed,
    show ¬i<0 by omega,show i≠0 by omega,show i≠1 by omega]

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Chime
