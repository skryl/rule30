import Rule30.BobbinLogicPendulumSignal

/-! The same tape carries an oscillator at the front. Its third
binary cell records one high per three sweeps through the first
failure of the rear marker, inclusive. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Pendulum.Tap
open HiddenTile.Ivy.Fifo (Word line)
set_option Elab.async false

def face (t : Nat) : Tape :=
  if t%3=0 then [4] else if t%3=1 then [0,1] else [3,0]

def front (n t : Nat) : Option Bool := (queue n t)[2]?

def tick (t : Nat) := (t%3==1)

theorem face.step (t : Nat) : send 3 (face t)=⟨beat t,face (t+1)⟩ := by
  have h : t%3=0 ∨ t%3=1 ∨ t%3=2 := by omega
  unfold face beat
  rcases h with h|h|h
  · rw [h,show (t+1)%3=1 by omega];rfl
  · rw [h,show (t+1)%3=2 by omega];rfl
  rw [h,show (t+1)%3=0 by omega];rfl

theorem face.read (t : Nat) (w : Word) :
    (children (face t)++w)[2]?=some (tick (t+1)) := by
  have e : 2<(children (face t)).length := by
    unfold face;split
    · decide
    split <;> decide
  rw [List.getElem?_append_left e]
  have h : t%3=0 ∨ t%3=1 ∨ t%3=2 := by omega
  unfold face tick
  rcases h with h|h|h
  · rw [h,show (t+1)%3=1 by omega];rfl
  · rw [h,show (t+1)%3=2 by omega];rfl
  rw [h,show (t+1)%3=0 by omega];rfl

variable {n t : Nat}

theorem right (h : Sync n t) : (turns (state n) t).write=3 := by
  have a := (Cut.agrees (splitAt n) t).mpr ((synced _ _).mp h) t (Nat.le_refl _)
  rwa [splitAt.state,splitAt.clock] at a

theorem initial (n : Nat) : ∃r,(turns (state n) 0).ones=face 0++r :=
  ⟨Action.rep block n++tag,rfl⟩

theorem leading (h : Sync n t) : ∃r,(turns (state n) (t+1)).ones=face (t+1)++r := by
  induction t with
  | zero =>
    obtain ⟨r,e⟩ := initial n
    rw [turns,turn,right h,e,send.append,face.step]
    exact ⟨_,rfl⟩
  | succ t ih =>
    obtain ⟨r,e⟩ := ih h.before
    rw [turns,turn,right h,e,send.append,face.step]
    exact ⟨_,rfl⟩

theorem front.ofLeading (h : ∃r,(turns (state n) t).ones=face t++r) :
    front n (t+1)=some (tick (t+1)) := by
  obtain ⟨r,e⟩ := h
  rw [front,next,e,children,List.flatMap_append]
  exact face.read _ _

theorem rhythm (h : Sync n t) : ∀i,i≤t+2 → front n i=some (tick i) := by
  intro i l
  cases i with
  | zero => rfl
  | succ i =>
    apply front.ofLeading
    cases i with
    | zero => exact initial n
    | succ i => exact leading (fun _ a => h _ (by omega))

theorem untilLow (h : Low n t) : ∀i,i≤t+2 → front n i=some (tick i) :=
  rhythm ((high _ _).mp h.1)

end Rule30.ForwardLoom.Bobbin.Fifo.Pendulum.Tap
