import Rule30.SparseTagScan

/-!
Misaligned tapes can produce one extra pass of marks. Each surviving
tile then occupies a position at which it cannot write or mark in
either half of the 14-command cycle.
-/
namespace Rule30.SparseTag

def flip (i : Phase) : Phase := ⟨(i.val+7)%14,by omega⟩
def block (i : Phase) (x : Token) := scan i (token x)

def read (i : Phase) : Line → Output
  | [] => ⟨i,[],[]⟩
  | x::xs =>
    let a := block i x
    let b := read (flip i) xs
    ⟨b.phase,a.queue++b.queue,a.flags++b.flags⟩

theorem flipped (i : Phase) (x : Token) : (block i x).phase=flip i := by
  have e : (token x).length=7 := by cases x with
    | none => rfl
    | some b => cases b <;> rfl
  exact Fin.ext (by rw [block,(size i _).1,e];rfl)

theorem check (i : Phase) (ts : Line) :
    Sweep i (stream ts) (read i ts).phase (stream (read i ts).queue)
      (true∈(read i ts).flags) := by
  induction ts generalizing i with
  | nil => exact (idle i).iff (by simp [read])
  | cons x xs ih =>
    have a := pass i (token x)
    change Sweep i _ (block i x).phase (stream (block i x).queue) (true∈(block i x).flags) at a
    rw [flipped] at a
    have e := a.join (ih (flip i))
    simp only [stream,List.flatMap_cons,read,List.flatMap_append]
    exact e.iff List.mem_append.symm

theorem preserve (i : Phase) : (flip i).val%7=i.val%7 := by
  change ((i.val+7)%14)%7=_
  omega


theorem offset (i : Phase) (ts : Line) : (read i ts).phase.val%7=i.val%7 := by
  induction ts generalizing i with
  | nil => rfl
  | cons _ xs ih => exact (ih _).trans (preserve i)

def Dead (r : Nat) (x : Token) :=
  ∀ i : Phase, i.val%7=r → (block i x).queue=[] ∧ true∉(block i x).flags

set_option maxHeartbeats 2000000 in
theorem collision (i : Phase) (h : i.val%7≠0) (x : Token) :
    ∀ y∈(block i x).queue, Dead (i.val%7) y := by
  cases x with
  | none => unfold Dead;revert h i;decide +kernel
  | some b => cases b <;> unfold Dead <;> revert h i <;> decide +kernel

theorem debris (i : Phase) (h : i.val%7≠0) (xs : Line) :
    ∀ y∈(read i xs).queue, Dead (i.val%7) y := by
  induction xs generalizing i with
  | nil => simp [read]
  | cons x xs ih =>
    intro y e
    rcases List.mem_append.mp e with p|p
    · exact collision _ h x _ p
    simpa only [preserve] using ih (flip i) (by rw [preserve];exact h) y p


theorem clean (i : Phase) (xs : Line) (h : ∀ x∈xs, Dead (i.val%7) x) :
    (read i xs).queue=[] ∧ true∉(read i xs).flags := by
  induction xs generalizing i with
  | nil => simp [read]
  | cons x xs ih =>
    obtain ⟨a,b⟩ := h x (List.mem_cons_self ..) i rfl
    obtain ⟨u,v⟩ := ih (flip i) (by
      intro y hy
      rw [preserve]
      exact h y (List.mem_cons_of_mem _ hy))
    simp [read,a,b,u,v]

theorem unaligned (i : Phase) (h : i.val%7≠0) (xs : Line) :
    Live i xs ↔ true∈(read i xs).flags := by
  let r := read i xs
  obtain ⟨u,v⟩ := clean r.phase r.queue (by
    dsimp only [r]
    rw [offset]
    exact debris i h xs)
  have e : ¬Live r.phase r.queue := by
    rw [Live,(check r.phase r.queue).whole,u]
    exact fun a => a.elim v (drained _)
  exact (check i xs).whole.trans (or_iff_left e)
