import Rule30.WatchHeadCanalSyncClock

/-! Every enabled candidate has the same prefix of actual Queue
commands as the all-zero case. The current command is still pending.
A different bit may change its duration and all later boundaries. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Sync
open Compass.Pulse (Word)
open Age.Writes (prog goal prior count last)

def marked (w : Word) := Halts CTS.next goal.marked (source w)

variable {w : Word} {j : Nat}

theorem opening (h : Grid.ready w j) (l : j<w.length) :
    ∃ b v, w[j]?=some b ∧ input w=prior j++b::v := by
  induction j generalizing w with
  | zero =>
    cases w with
    | nil => contradiction
    | cons b w => exact ⟨b,input w,rfl,rfl⟩
  | succ j ih =>
    cases w with
    | nil => contradiction
    | cons b w =>
      cases b
      · have r : Grid.ready w j := fun i q => Nat.le_of_succ_le_succ (h _ (.tail q))
        obtain ⟨b,v,p,g⟩ := ih r (by simpa using l)
        exact ⟨b,v,p,by rw [input,g];rfl⟩
      have := h 0 (.head w)
      omega

theorem trace (h : Grid.ready w j) (l : j<w.length) :
    let s := source w
    let k := 2*j+1
    let z := iterateSource CTS.next s k
    z.phase=goal.mark ∧ z.tape.head?=w[j]? ∧ Age.Writes.count s k=j+1 ∧
      (∀ i<k, ¬goal.marked (iterateSource CTS.next s i)) := by
  obtain ⟨b,v,p,g⟩ := opening h l
  obtain ⟨e,r,t⟩ := Age.Writes.trace j (b::v)
  dsimp only [source]
  rw [g,e,p]
  exact ⟨rfl,rfl,r,t⟩

theorem now (h : Grid.ready w j) (l : j<w.length) :
    goal.marked (iterateSource CTS.next (source w) (2*j+1)) ↔ w[j]?=some true := by
  obtain ⟨p,g,_⟩ := trace h l
  exact ⟨fun e => g.symm.trans e.2,fun e => ⟨p,g.trans e⟩⟩

theorem blank (m : Nat) :
    input (List.replicate (m+1) false)=Age.Writes.tape m false := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.replicate_succ,input,ih];rfl

theorem absent (h : true∉w) : ¬marked w := by
  have p : w=List.replicate w.length false := by
    induction w with
    | nil => rfl
    | cons b w ih =>
      cases b
      · rw [List.length_cons,List.replicate_succ]
        exact congrArg (List.cons _) (ih (by simpa using h))
      simp at h
  rw [marked,source,p]
  cases w.length with
  | zero =>
    rintro ⟨i,e⟩
    exact Queue.silent (p:=goal) (c:=CTS.initial prog []) rfl i e
  | succ m =>
    rw [blank]
    exact fun g => Bool.false_ne_true ((Age.Writes.target m false).mp g)

theorem answer (w : Word) : marked w ↔ true∈w := by
  constructor
  · exact fun p => Classical.byContradiction fun e => absent e p
  intro h
  obtain ⟨j,e⟩ := (Grid.occurs w).mp h
  exact ⟨_,(now (Grid.readyAt e) e.hit.2).mpr e.hit.1⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Sync
