import Rule30.Basic

/-!
A one-bit loop moving one site left per three ticks. A period-five left
tail and two fixed sites suffice. Its first two rounds implement a
conditional load. No right-hand background condition is needed.
-/
namespace Rule30.Loop

/-- In increasing site order the negative half-line is ...11100 11100 01. -/
def bg (i : Int) : Bool := decide ((i+2)%5 < 3)
def marker (i : Int) : Bool := if i = -1 then true else if i = -2 then false else bg i
def Prefix (x : Row) : Prop := ∀ i < 0, x i = marker i

/-- The coordinate origin follows the data bit at the end of each round. -/
def turn (x : Row) : Row := fun i => run x 3 (i-1)
def frame (x : Row) (k : Nat) : Row := fun i => run x (3*k) (i-k)

private theorem translate (x : Row) (j : Int) (t : Nat) (i : Int) :
    run (fun a => x (a-j)) t i = run x t (i-j) := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
    simp only [run, step, ih]
    congr 2 <;> omega

theorem frame_run (x : Row) (k t : Nat) (i : Int) :
    run (frame x k) t i = run x (3*k+t) (i-k) := by
  rw [run_add]
  exact translate _ _ _ _

theorem frame_succ (x : Row) (k : Nat) : frame x (k+1) = turn (frame x k) := by
  funext i
  rw [turn, frame_run, frame, Nat.mul_succ, show i-↑(k+1) = i-1-k by omega]

private def two (a b c d e : Bool) :=
  localRule (localRule a b c) (localRule b c d) (localRule c d e)
private def three (a b c d e f g : Bool) :=
  localRule (two a b c d e) (two b c d e f) (two c d e f g)

private theorem unfold_turn (x : Row) (i : Int) : turn x i =
    three (x (i-4)) (x (i-3)) (x (i-2)) (x (i-1)) (x i) (x (i+1)) (x (i+2)) := by
  simp only [turn, run, step, three, two]
  congr 4 <;> omega

/-- The infinite periodic part advances by the required phase. -/
private theorem phase (i : Int) : turn bg i = bg i := by
  rw [unfold_turn]
  have shift (j k : Int) : bg (j-k) = bg (j%5-k) := by
    unfold bg
    rw [show (j-k+2)%5 = (j%5-k+2)%5 by omega]
  have shift' (j k : Int) : bg (j+k) = bg (j%5+k) := by
    unfold bg
    rw [show (j+k+2)%5 = (j%5+k+2)%5 by omega]
  have table (r : Fin 5) :
      three (bg (↑r.val-4)) (bg (↑r.val-3)) (bg (↑r.val-2)) (bg (↑r.val-1))
        (bg r.val) (bg (↑r.val+1)) (bg (↑r.val+2)) = bg r.val := by
    decide +revert
  let r : Fin 5 := ⟨(i%5).toNat, by omega⟩
  have h := table r
  rw [show (↑r.val:Int) = i%5 by change (((i%5).toNat:Int)) = i%5; omega] at h
  have same : bg i = bg (i%5) := by simpa using shift i 0
  rw [shift i 4, shift i 3, shift i 2, shift i 1, shift' i 1, shift' i 2, same, h]

variable {x : Row}

/-- The prefix regenerates independently of every cell to its right. -/
theorem Prefix.next (h : Prefix x) : Prefix (turn x) := by
  intro i hi
  by_cases far : i ≤ -5
  · have match_bg (j : Int) (hj : j ≤ -3) : x j = bg j := by
      rw [h j (by omega), marker, if_neg (by omega), if_neg (by omega)]
    rw [unfold_turn, match_bg _ (by omega), match_bg _ (by omega), match_bg _ (by omega),
      match_bg _ (by omega), match_bg _ (by omega), match_bg _ (by omega),
      match_bg _ (by omega), ← unfold_turn, phase, marker, if_neg (by omega), if_neg (by omega)]
  have small (a b : Bool) :
      three (marker (-8)) (marker (-7)) (marker (-6)) (marker (-5)) (marker (-4))
        (marker (-3)) (marker (-2)) = marker (-4) ∧
      three (marker (-7)) (marker (-6)) (marker (-5)) (marker (-4)) (marker (-3))
        (marker (-2)) (marker (-1)) = marker (-3) ∧
      three (marker (-6)) (marker (-5)) (marker (-4)) (marker (-3)) (marker (-2))
        (marker (-1)) a = marker (-2) ∧
      three (marker (-5)) (marker (-4)) (marker (-3)) (marker (-2)) (marker (-1))
        a b = marker (-1) := by decide +revert
  have e := small (x 0) (x 1)
  unfold Prefix at h
  rcases show i = -4 ∨ i = -3 ∨ i = -2 ∨ i = -1 by omega with rfl|rfl|rfl|rfl <;>
    rw [unfold_turn] <;> simp (disch := decide) only [h]
  · exact e.1
  · exact e.2.1
  · exact e.2.2.1
  · exact e.2.2.2

/-- The three new sites depend on at most five variable bits. -/
private def first (r c d : Bool) := three false false false true r c d
private def second (r c d e : Bool) := three false false true r c d e
private def third (r c d e f : Bool) := three false true r c d e f

private theorem ports (h : Prefix x) :
    turn x 0 = first (x 0) (x 1) (x 2) ∧
    turn x 1 = second (x 0) (x 1) (x 2) (x 3) ∧
    turn x 2 = third (x 0) (x 1) (x 2) (x 3) (x 4) := by
  unfold Prefix at h
  simp (disch := decide) only [unfold_turn, h]
  exact ⟨rfl,rfl,rfl⟩

theorem Prefix.nand (h : Prefix x) : run x 3 (-1) = !(x 0 && (x 1 || x 2)) := by
  change turn x 0 = _
  rw [(ports h).1]
  exact (show ∀ a b c : Bool, first a b c = !(a && (b || c)) by decide) _ _ _

/-- The guard at site 1 closes the loop for either possible stored bit. -/
structure Ready (x : Row) (b : Bool) : Prop where
  left : Prefix x
  bit : x 0 = b
  guard : x 1 = true

/-- An unguarded start selects one of two independent inputs and installs
the guard. The right continuation beyond the selector is unrestricted. -/
theorem load (h : Prefix x) : Ready (turn (turn x)) (if x 1 then x 0 else x 2) := by
  have mux (r c d e f g : Bool) :
      first (first r c d) (second r c d e) (third r c d e f) = (if c then r else d) ∧
      second (first r c d) (second r c d e) (third r c d e f) g = true := by
    decide +revert +kernel
  obtain ⟨p,q,u⟩ := ports h
  obtain ⟨p',q',_⟩ := ports h.next
  refine ⟨h.next.next,?_,?_⟩
  · rw [p',p,q,u]
    exact (mux _ _ _ _ _ false).1
  · rw [q',p,q,u]
    exact (mux _ _ _ _ _ _).2

variable {b : Bool}

theorem Ready.next (h : Ready x b) : Ready (turn x) (!b) := by
  obtain ⟨p,q,_⟩ := ports h.left
  refine ⟨h.left.next,?_,?_⟩
  · rw [p,h.bit,h.guard]
    exact (show ∀ a c, first a true c = !a by decide) _ _
  · rw [q,h.bit,h.guard]
    exact (show ∀ a c d, second a true c d = true by decide) _ _ _

theorem Ready.write (h : Ready x b) : run x 1 1 = !b := by
  change localRule (x 0) (x 1) (x 2) = _
  simp [localRule,h.bit,h.guard]

theorem Ready.reread (h : Ready x b) : run x 2 0 = b := by
  have a : x (-1) = true := h.left (-1) (by decide)
  have c : x (-2) = false := h.left (-2) (by decide)
  change two (x (-2)) (x (-1)) (x 0) (x 1) (x 2) = _
  simp [two,localRule,a,c,h.bit,h.guard]

def choose (x : Row) := if x 1 then x 0 else x 2

/-- On a single orbit every sixth tick retains the selected input.
At the midway point the loop stores the inverse. -/
theorem cycle (h : Prefix x) (k : Nat) :
    Ready (frame x (2+2*k)) (choose x) ∧ Ready (frame x (2+2*k+1)) (!(choose x)) := by
  have even : Ready (frame x (2+2*k)) (choose x) := by
    induction k with
    | zero =>
      have init : frame x 0 = x := by funext i; simp [frame,run]
      change Ready (frame x (0+1+1)) (choose x)
      rw [frame_succ,frame_succ,init]
      exact load h
    | succ k ih =>
      rw [show (2+2*(k+1)) = 2+2*k+1+1 by omega,frame_succ,frame_succ]
      simpa using ih.next.next
  exact ⟨even, by rw [frame_succ]; exact even.next⟩

/-- Each round goes right, comes back to the very same physical site,
and then takes one more step left to set up the following round. -/
theorem round {k : Nat} (h : Ready (frame x k) b) :
    run x (3*k) (-↑k) = b ∧
    run x (3*k+1) (1-↑k) = !b ∧
    run x (3*k+2) (-↑k) = b ∧
    run x (3*k+3) (-1-↑k) = !b := by
  have a := h.bit
  have w := h.write
  have r := h.reread
  have z := h.next.bit
  rw [frame, Int.zero_sub] at a
  rw [frame_run] at w
  rw [frame_run, Int.zero_sub] at r
  rw [turn, frame_run, Int.zero_sub] at z
  exact ⟨a,w,r,z⟩

theorem retained (h : Prefix x) (k : Nat) :
    run x (6+6*k) (-2-2*↑k) = choose x ∧
    run x (9+6*k) (-3-2*↑k) = !(choose x) := by
  obtain ⟨even,odd⟩ := cycle h k
  have a := (round even).1
  have b := (round odd).1
  rw [show 6+6*k = 3*(2+2*k) by omega, show 9+6*k = 3*(2+2*k+1) by omega,
    show -2-2*(k:Int) = -↑(2+2*k) by omega, show -3-2*(k:Int) = -↑(2+2*k+1) by omega]
  exact ⟨a,b⟩

/-- A diagnostic changes a single cell after it is sampled. -/
def set (x : Row) (j : Int) (v : Bool) : Row := fun i => if i = j then v else x i

theorem Ready.set_input (h : Ready x b) (v : Bool) : Ready (set x 0 v) v :=
  ⟨fun i hi => by rw [set, if_neg (by omega), h.left i hi],by simp [set],by simp [set,h.guard]⟩

/-- Changing the rightward write produces *exactly* the same full row
as changing the stored bit before the update. This is stronger than a
correlation between two sampled sites. -/
theorem Ready.change_write (h : Ready x b) (v : Bool) :
    set (step x) 1 v = step (set x 0 (!v)) := by
  funext i
  have a : x (-1) = true := h.left (-1) (by decide)
  by_cases high : i = 1
  · subst i
    simp [set,step,localRule,h.guard]
  by_cases orig : i = 0
  · subst i
    simp [set,step,localRule,h.guard]
  by_cases low : i = -1
  · subst i
    simp [set,step,localRule,a]
  simp [set,step,high,orig,show i-1 ≠ 0 by omega,show i+1 ≠ 0 by omega]

/-- The substituted write is reread, and the next round begins in a
well-formed state carrying that write. The assertion works in every round
and can itself be iterated on a diagnostic copy. -/
theorem Ready.response (h : Ready x b) (v : Bool) :
    let y := set (step x) 1 v
    step y 0 = !v ∧ Ready (fun i => run y 2 (i-1)) v := by
  dsimp only
  rw [h.change_write]
  have a := h.set_input (!v)
  refine ⟨a.reread,?_⟩
  have z := a.next
  rw [Bool.not_not] at z
  change Ready (turn (set x 0 (!v))) v
  exact z

/-- Changing just the reread cell flips the next stored value. No claim
about the subsequent guard is needed for this second intervention. -/
theorem Ready.change_read (h : Ready x b) (v : Bool) :
    step (set (run x 2) 0 v) (-1) = !v := by
  have a : x (-1) = true := h.left (-1) (by decide)
  have c : x (-2) = false := h.left (-2) (by decide)
  have d : x (-3) = false := h.left (-3) (by decide)
  have e : x (-4) = false := h.left (-4) (by decide)
  change localRule (run x 2 (-2)) (run x 2 (-1)) v = _
  change localRule (two (x (-4)) (x (-3)) (x (-2)) (x (-1)) (x 0))
    (two (x (-3)) (x (-2)) (x (-1)) (x 0) (x 1)) v = _
  simp [two,localRule,a,c,d,e,h.guard]

/-- A finite patch of five sites suffices on the period-five left tail.
A blank right half-line is a convenient choice. -/
def seed (r c d : Bool) : Row := fun i =>
  if i < 0 then marker i else if i = 0 then r else if i = 1 then c else if i = 2 then d else false

theorem initialized (r c d : Bool) : Prefix (seed r c d) := by
  intro i hi
  rw [seed, if_pos hi]

theorem selector (r c d : Bool) (k : Nat) :
    run (seed r c d) (6+6*k) (-2-2*↑k) = if c then r else d :=
  (retained (initialized r c d) k).1

/-- Once written, the next stored value persists every two rounds. -/
theorem Ready.six (h : Ready x b) (k : Nat) :
    run x (6*k) (-2*↑k) = b := by
  cases k with
  | zero => simpa [run] using h.bit
  | succ k =>
    have read := (retained h.left k).1
    rw [choose,h.guard,h.bit,if_pos rfl] at read
    rwa [show 6*(k+1) = 6+6*k by omega, show -2*(↑(k+1):Int) = -2-2*k by omega]

/-- An overwrite on a diagnostic copy at the write tick changes arbitrarily
late samples. Time is measured from that tick, and only site 1 is set. -/
theorem Ready.retain_write (h : Ready x b) (v : Bool) (k : Nat) :
    run (set (step x) 1 v) (2+6*k) (-1-2*↑k) = v := by
  have read := (h.response v).2.six k
  rw [translate] at read
  rw [run_add,show -1-2*(k:Int) = -2*k-1 by omega]
  exact read

end Rule30.Loop
