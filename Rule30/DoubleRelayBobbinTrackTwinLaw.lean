import Rule30.DoubleRelayBobbinTrackTwinMoves

/-! Each live instruction has one or two authenticated controller sweeps. The actual separator receives parity of one bank. Its broadcast restores a single right-hand token if and only if the tested register was zero. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Twin
open Weave.Counter (Program Move Path Safe)
set_option Elab.async false

variable {Q : Type} {u v : Bank} {s : Two.Config Q} {p : Program Q}

def value (s : Two.Config Q) (d : Bool) := if d then s.x else s.y

def Fit (s : Two.Config Q) (u : Bank) := ∀d,size d u=2^value s d

def Holds (s : Two.Config Q) (w : List (Cell Q)) :=
  ∃u v, Fit s u ∧ Fit s v ∧ w=load s.pc u v

theorem loaded (s : Two.Config Q) : Holds s (compact s) := by
  have a : Fit s (initial s) := by
    intro d
    rw [initial,size_append,size_repeat,size_repeat]
    cases d <;> simp [value]
  exact ⟨_,_,a,a,rfl⟩

theorem same (a : Fit s u) (b : Fit s v) (d : Bool) : size d u=size d v :=
  (a d).trans (b d).symm

theorem tested (a : Fit s u) (d : Bool) : odd (size d u)=decide (value s d=0) := by
  rw [a d,parityPower]

private theorem up (p : Program Q) (s : Two.Config Q) (h : mode (p s.pc)=.localStep) :
    (Two.step p s).pc=dest s.pc false (p s.pc) ∧
    ∀d,value (Two.step p s) d =
      if d=axis (p s.pc) then value s d+1 else value s d := by
  rw [Two.step]
  cases e : p s.pc <;> rw [e] at h <;> try contradiction
  all_goals exact ⟨rfl,fun d => by cases d <;> rfl⟩

private theorem down (p : Program Q) (s : Two.Config Q) (h : mode (p s.pc)=.prefix) :
    (Two.step p s).pc=dest s.pc (decide (value s (axis (p s.pc))=0)) (p s.pc) ∧
    ∀d,value (Two.step p s) d =
      if d=axis (p s.pc) then value s d-1 else value s d := by
  cases e : p s.pc <;> rw [e] at h <;> try contradiction
  · by_cases a : s.x=0
    all_goals simp [Two.step,e,value,axis,dest,a]
    all_goals intro d;cases d <;> simp [a]
  · by_cases a : s.y=0
    all_goals simp [Two.step,e,value,axis,dest,a]
    all_goals intro d;cases d <;> simp [a]

theorem doubled (a : Fit s u) (h : mode (p s.pc)=.localStep) :
    Fit (Two.step p s) (twice (axis (p s.pc)) u) := by
  intro d
  rw [size_twice,a d,(up _ _ h).2]
  split <;> simp [Nat.pow_succ,Nat.mul_comm]

theorem leftHalf (a : Fit s u) (h : mode (p s.pc)=.prefix) :
    Fit (Two.step p s) (halve (axis (p s.pc)) false u) := by
  intro d
  rw [size_halve,a d,(down _ _ h).2]
  split
  · exact firstPower _
  rfl

theorem rightHalf (a : Fit s u) (h : mode (p s.pc)=.prefix) :
    let x := axis (p s.pc)
    let b := decide (value s x=0)
    Fit (Two.step p s) (finish x b (halve x b u)) := by
  dsimp only
  intro d
  rw [size_finish,size_halve,a d,(down _ _ h).2]
  by_cases e : d=axis (p s.pc)
  · subst d
    simpa using secondPower (value s (axis (p s.pc)))
  simp [e]

def advance (p : Program Q) (w : List (Cell Q)) :=
  let c := controller p
  if kind c w=.prefix then step c (step c w) else step c w

theorem instruction (p : Program Q) (s : Two.Config Q) (w : List (Cell Q))
    (e : Holds s w) (n : ¬Two.stopped p s) :
    Holds (Two.step p s) (advance p w) ∧ Path (controller p) w (advance p w) := by
  obtain ⟨u,v,a,b,rfl⟩ := e
  have z : mode (p s.pc)=.localStep ∨ mode (p s.pc)=.prefix := by
    unfold Two.stopped at n
    cases g : p s.pc <;> first | exact Or.inl rfl | exact Or.inr rfl | contradiction
  rw [advance,loadedKind]
  rcases z with h|h
  · have x := increment p s.pc u v (same a b _) h
    rw [h,if_neg (by decide),x.step]
    exact ⟨⟨_,_,doubled a h,doubled b h,by rw [(up _ _ h).1]⟩,.single x⟩
  have x := split p s.pc u v (same a b _) h
  dsimp only at x
  rw [tested a] at x
  rw [h,if_pos rfl,x.step,(release ..).step]
  refine ⟨?_,.cons x (.single (release ..))⟩
  exact ⟨_,_,leftHalf a h,rightHalf b h,by rw [(down _ _ h).1]⟩

theorem done (p : Program Q) (s : Two.Config Q) (w : List (Cell Q))
    (h : Holds s w) (z : Two.stopped p s) : Move (controller p) w [] := by
  obtain ⟨u,v,a,b,rfl⟩ := h
  exact halt p s.pc u v (same a b _) (by rw [show p s.pc=.halt from z];rfl)

end Rule30.DoubleRelay.Bobbin.Track.Twin
