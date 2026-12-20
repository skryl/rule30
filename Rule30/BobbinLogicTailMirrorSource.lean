import Rule30.BobbinLogicTailMirrorOrbit

/-! A prefix-free framing lets either independently encoded operand
end first. At its first differing bit, the source distinguishes the
two possible orders. Exactly equal words exhaust the binary source. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Mirror
open HiddenTile.Ivy.Fifo (Word line)
set_option Elab.async false

def frame : Word → Word
  | [] => [false]
  | b::x => true::b::frame x

def time : Word → Word → Nat
  | [],[] => 4
  | [],_::_ | _::_,[] => 2
  | a::x,b::y => if a=b then 4+time x y else 4

def order : Word → Word → Ordering := List.compareLex compare

theorem sameOrder (x y : Word) : order x y=.eq ↔ x=y := by
  unfold order
  induction x generalizing y with
  | nil => cases y <;> simp [List.compareLex]
  | cons a x ih =>
    cases y with
    | nil => simp [List.compareLex]
    | cons b y =>
      cases a <;> cases b <;> simp [List.compareLex,ih]

theorem decideOrder (x y : Word) :
    result (turns (board (frame x) (frame y)) (time x y)) (order x y) := by
  induction x generalizing y with
  | nil =>
    cases y with
    | nil => rfl
    | cons b y => exact mismatch false true (by decide) [] (b::frame y)
  | cons a x ih =>
    cases y with
    | nil => exact mismatch true false (by decide) (a::frame x) []
    | cons b y =>
      rw [time,frame,frame]
      by_cases g : a=b
      · subst b
        rw [if_pos rfl,show 4=2+2 by rfl,turns.add,turns.add,same,same]
        cases a <;> exact ih y
      rw [if_neg g,show 4=2+2 by rfl,turns.add,same]
      cases a <;> cases b <;> first | contradiction | exact mismatch _ _ g _ _

theorem verdict {s : State} {o : Ordering} (h : result s o) : drains s ↔ o=.eq := by
  cases s with
  | mk p w =>
    cases o with
    | eq => exact ⟨fun _ => rfl,fun _ => ⟨0,h⟩⟩
    | lt =>
      obtain ⟨rfl,t,v⟩ := h
      exact iff_of_false (live (.inl rfl) t (List.ne_nil_of_mem v)) (by decide)
    | gt =>
      obtain ⟨rfl,t,v⟩ := h
      exact iff_of_false (live (.inr rfl) t (List.ne_nil_of_mem v)) (by decide)

def left (x : Word) := (west (frame x)).flatMap Gate.slot
def right (y : Word) := Energy.literal 2 (east (frame y))
def input (x y : Word) := left x++right y

theorem install (x y : Word) : scan 0 (input x y)=board (frame x) (frame y) := by
  have e : input x y=Energy.literal 2 (west (frame x)++east (frame y)) := by
    simp only [input,left,right,Energy.literal,List.flatMap_append,List.append_assoc]
  rw [e,Energy.install];rfl

def atDecision (x y : Word) := stamp (input x y) (time x y)

theorem reports (x y : Word) :
    result (read (input x y) (atDecision x y)) (order x y) := by
  rw [atDecision,Fifo.exact,install]
  exact decideOrder x y

/-- There is no external time bound or decision in the two encoders. -/
theorem equality (x y : Word) :
    (∃t,line source (left x++right y) t=[]) ↔ x=y := by
  change (∃t,line source (input x y) t=[]) ↔ x=y
  rw [Fifo.halt,install,Depth.drop _ (time x y),verdict (decideOrder x y),sameOrder]

theorem smaller {x y : Word} (l : order x y=.lt) :
    let s := read (input x y) (atDecision x y)
    s.write=0 ∧ turns s 2=s ∧ 2∈s.ones := by
  have h := reports x y
  rw [l] at h
  cases g : read (input x y) (atDecision x y) with
  | mk p w =>
    rw [g] at h
    obtain ⟨rfl,t,v⟩ := h
    exact ⟨rfl,spin t,v⟩

theorem greater {x y : Word} (l : order x y=.gt) :
    let s := read (input x y) (atDecision x y)
    s.write=4 ∧ 0<rate s.ones ∧
      ∀n,(turns s (3*n)).ones.length=s.ones.length+n*rate s.ones := by
  have h := reports x y
  rw [l] at h
  cases g : read (input x y) (atDecision x y) with
  | mk p w =>
    rw [g] at h
    obtain ⟨rfl,t,v⟩ := h
    exact ⟨rfl,List.length_pos_of_mem (List.mem_filter.mpr ⟨v,by decide⟩),grow t⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Mirror
