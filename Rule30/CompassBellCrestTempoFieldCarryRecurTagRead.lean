import Rule30.CompassBellCrestTempoFieldCarryRecurTagMatch

/-! The head is read from one cell at the first launch and two
adjacent cells give phase and head at the second. The address of
each of these windows is fixed for all turns and tapes. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Recur.Tag
open Pulse (Word)

def symbol (s : Entry) := (s.phase.val,s.tape.head?)
def firstRead (x : Row) := (phase (!x (-1063)),some (!x (-1063)))
def replyRead (x : Row) := (phase (x (-1072))+1,some (!x (-1071)))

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

theorem interpreted (w : Word) (k : Nat) :
    firstRead (run (seed w) (period*k+1100))=symbol (go (start w) (date w k)) ∧
    replyRead (run (seed w) (reply (seed w) k))=symbol (go (start w) (date w k+1)) := by
  obtain ⟨_,a,_,b,c,_⟩ := raw w k
  obtain ⟨s,t,u,v⟩ := consecutive w k
  rw [firstRead,replyRead,a,b,c,Bool.not_not,Bool.not_not,symbol,symbol,s,t,u,v]
  exact ⟨rfl,rfl⟩

theorem every (w : Word) (i : Nat) (l : begin w≤i)
    (h : (go (start w) i).tape.head?=some true) :
    ∃k,(i=date w k ∧ firstRead (run (seed w) (period*k+1100))=symbol (go (start w) i)) ∨
       (i=date w k+1 ∧ replyRead (run (seed w) (reply (seed w) k))=symbol (go (start w) i)) := by
  obtain ⟨k,d,e⟩ := window w i l
  obtain ⟨v,p⟩ := heads w k
  rw [date] at e
  have q : (block (current w k) (menu w k)).length=(piece (menu w k)).length := by
    simp [block,piece]
  rw [show i=date w k+(i-date w k) by omega,plus,p,
    fromTape _ _ _ (by rw [List.length_append];omega),
    List.getElem?_append_left (by omega)] at h
  refine ⟨k,?_⟩
  rcases blockHead _ _ _ h with g|g
  · rw [show i=date w k by omega]
    exact Or.inl ⟨rfl,(interpreted _ _).1⟩
  rw [show i=date w k+1 by omega]
  exact Or.inr ⟨rfl,(interpreted _ _).2⟩

theorem exterior (w : Word) :
    Rotor.Front.Pulse.eventuallyRepeats (seed w) ∧ ∀i>1,seed w i=false := by
  constructor
  · exact periodic (menu w) false (n:=w.length) (k:=1) (by decide)
      (fun j l => by rw [fresh w j l,fresh w _ (by omega)])
  intro i g
  simp [seed,initial,Two.Feedback.Five.Guarded.seed,
    show ¬i<0 by omega,show i≠0 by omega,show i≠1 by omega]

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Recur.Tag
