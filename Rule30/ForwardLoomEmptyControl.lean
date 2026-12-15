import Rule30.ForwardLoomEmptyEven

/-! A literal scan for a surviving pair, then a second literal
scan to recover the phase. Both scans use the live register. -/
namespace Rule30.ForwardLoom.PairRead.Empty
open Switch (State Command applyTo)

def seek : State → Bool → State
  | .first, _ => .first
  | .second, true => .first
  | .second, false => .third
  | .third, _ => .second

def advance : State → Bool → State
  | .first, _ => .first
  | .second, _ => .third
  | .third, _ => .second

def literal (f : State → Bool → State) (p : Phase) (b : Bool) : Command := fun s =>
  if b then
    if p=0 then f s false else if p=1 then f s true else s
  else s

def reset (p : Phase) : Command := fun s =>
  if p.val%2=0 ∧ s=.first then start p else .first

def emit : Command := fun s => if s=.third then .third else .first

theorem folded (f : State → Bool → State) (p : Phase) (w : Word) (s : State) :
    (PairRead.pass (literal f) p w).foldl applyTo s=(writes p w).foldl f s := by
  induction w generalizing p s with
  | nil => rfl
  | cons b w ih =>
    rw [PairRead.pass,List.foldl_cons,ih,writes,List.foldl_append]
    rcases phases p with rfl|rfl|rfl|rfl <;> cases b <;> rfl

theorem hold (w : Word) :
    w.foldl seek .first=.first ∧ w.foldl advance .first=.first := by
  induction w with
  | nil => exact ⟨rfl,rfl⟩
  | cons b w ih => exact ih

theorem lookup (p : Phase) (h : Even p) (w : Word) :
    w.foldl seek (start p)=.first ↔ total p w≠0 := by
  induction w generalizing p with
  | nil =>
    rcases h with rfl|rfl <;> simp [total,start]
  | cons b w ih =>
    rw [List.foldl_cons,total]
    have a := ih _ (shifted h)
    rcases h with rfl|rfl <;> cases b <;>
      simp [start,seek,write,(hold w).1] at a ⊢ <;> exact a

theorem finalPhase (p : Phase) (h : Even p) (w : Word) :
    w.foldl advance (start p)=start (finish p w) := by
  induction w generalizing p with
  | nil => rfl
  | cons b w ih =>
    rw [List.foldl_cons,finish]
    have t : advance (start p) b=start (p+2) := by
      rcases h with rfl|rfl <;> rfl
    rw [t]
    exact ih _ (shifted h)

def evaluation (p : Phase) (w : Word) :=
  emit (w.foldl advance (reset p (w.foldl seek (start p))))

theorem solution (p : Phase) (w : Word) :
    stops p (expand w) ↔ evaluation p w=.first := by
  by_cases e : p.val%2=0
  · have h : Even p := by
      unfold Even;revert p;decide
    rw [criterion p h,evaluation,reset]
    by_cases a : total p w=0
    · have z : w.foldl seek (start p)≠.first := fun u => (lookup p h w).mp u a
      rw [if_neg (fun q => z q.2),(hold w).2]
      exact iff_of_true (Or.inl a) rfl
    rw [if_pos ⟨e,(lookup p h w).mpr a⟩,finalPhase p h]
    rcases evenFinish p h w with q|q <;> rw [q] <;> simp [a,emit,start]
  have h : Odd p := by
    unfold Odd;revert p;decide
  rw [evaluation,reset,if_neg (fun q => e q.1),(hold w).2]
  exact iff_of_true (drains p h w) rfl

def commands (w : Word) :=
  PairRead.pass (literal seek) 0 w ++
    (reset (phase 0 w) :: PairRead.pass (literal advance) 0 w) ++ [emit]

theorem count (w : Word) : (commands w).length=2*w.length+2 := by
  rw [commands,List.length_append,List.length_append,PairRead.length,
    List.length_cons,PairRead.length,List.length_cons,List.length_nil]
  omega

theorem source (w : Word) :
    Halts CTS.next CTS.halted (CTS.initial prog w) ↔
      (commands w).foldl applyTo (initial w)=.first := by
  change stops 0 w ↔ _
  rw [first,solution,commands,List.foldl_append,List.foldl_append,
    List.foldl_cons,List.foldl_cons,folded,folded]
  rfl

end Rule30.ForwardLoom.PairRead.Empty
