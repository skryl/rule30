import Rule30.CenterMasks

/-!
A certificate for excluding individual periodic words. During a cycle,
each candidate class of right prefixes must either fall into an earlier
class or give a prescribed right neighbor at every low input. Forever
descending is impossible, and a fixed response would violate no_pair.
-/

namespace Rule30.Center.Cycle
open Masks Reverse

/-- At a high input the output is masked by the OR in Rule 30. -/
def mask (n : Nat) (input predicted : Bool) :=
  if input then full n else if predicted then full n ^^^ zeroes n 0 else zeroes n 0

/-- Scan the cycle backward. The first set forces the old class.
The second set either forces that class or predicts the outputs and
returns to the proposed class. Read q in little-endian order. -/
def sweep (n old proposed : Nat) : List Bool → Nat → Nat × Nat
  | [], _ => (old,proposed)
  | c::cs, q =>
    let rem := sweep n old proposed cs (q / 2)
    let lower := pre n c rem.1
    let upper := pre n c rem.2
    (lower, lower ||| (upper &&& mask n c (q.testBit 0)))

/-- d unverified iterations suggest the next class of prefixes. -/
def candidate (n : Nat) (w : List Bool) (old q : Nat) : Nat → Nat
  | 0 => full n
  | d+1 => (sweep n old (candidate n w old q d) w q).2

/-- Verify one step of the construction. An incorrect suggestion
contributes no additional states to the certificate. -/
def extend (n : Nat) (w : List Bool) (old q d : Nat) :=
  let a := candidate n w old q d
  let b := (sweep n old a w q).2
  if a &&& b = a then old ||| a else old

def collect (n : Nat) (w : List Bool) (old : Nat) : List (Nat × Nat) → Nat
  | [] => old
  | (q,d)::rs => collect n w (extend n w old q d) rs

def check (n : Nat) (w : List Bool) (rs : List (Nat × Nat)) :=
  collect n w 0 rs = full n

def Reads (x : Row) (i : Int) (w : List Bool) :=
  ∀ j : Nat, ∀ h : j < w.length, run x j i = w[j]

def Response (x : Row) (i : Int) (w : List Bool) (q : Nat) :=
  ∀ j < w.length, run x j i = false → run x j (i+1) = q.testBit j

def Member (x : Row) (i : Int) (n a : Nat) :=
  a.testBit (word x (i+1) n) = true

def Cycles (x : Row) (i : Int) (w : List Bool) :=
  Reads x i w ∧ Repeats x i 0 w.length

def Absent (n : Nat) (w : List Bool) (a : Nat) :=
  ∀ {x i b}, Edge x b → Cycles x i w → Member x i n a → False

variable {x : Row} {i b : Int} {n q d old a : Nat} {w : List Bool}

theorem mask_ok (pos : 0<n) {v : Bool} (low : x i = false)
    (h : Member x i n (mask n (x i) v)) : x (i+1) = v := by
  rw [Member,mask,low] at h
  have bit : (word x (i+1) n).testBit 0 = x (i+1) := by
    simpa using word_bit x (i+1) pos
  cases v <;>
    simp [full_bit,short,zeroes_bit pos (short x (i+1) n),bit,Nat.testBit_xor] at h <;>
    exact h

theorem sweep_ok (pos : 0<n) (input : Reads x i w) :
    (Member x i n (sweep n old a w q).1 → Member (run x w.length) i n old) ∧
    (Member x i n (sweep n old a w q).2 →
      Member (run x w.length) i n old ∨
      (Member (run x w.length) i n a ∧ Response x i w q)) := by
  induction w generalizing x q with
  | nil =>
    refine ⟨fun h => h,fun h => .inr ⟨h,?_⟩⟩
    intro j hj
    simp at hj
  | cons c cs ih =>
    have first : x i = c := input 0 (by simp)
    have rest : Reads (step x) i cs := by
      intro j hj
      have e := input (j+1) (by simpa using hj)
      change run x (j+1) i = cs[j] at e
      rw [Nat.add_comm j 1,run_add] at e
      exact e
    obtain ⟨lower,upper⟩ := ih (q:=q/2) rest
    rw [List.length_cons,Nat.add_comm cs.length 1,run_add]
    change (_ → Member (run (step x) cs.length) i n old) ∧
      (_ → Member (run (step x) cs.length) i n old ∨
        Member (run (step x) cs.length) i n a ∧ _)
    rw [← first,sweep]
    constructor
    · intro h; exact lower (pre_step _ _ _ _ h)
    intro h
    rw [Member,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with h|h
    · exact .inl (lower (pre_step _ _ _ _ h))
    rw [Nat.testBit_and,Bool.and_eq_true] at h
    rcases upper (pre_step _ _ _ _ h.1) with hit | ⟨ready,observed⟩
    · exact .inl hit
    refine .inr ⟨ready,?_⟩
    intro j hj hz
    cases j with
    | zero => exact mask_ok pos hz h.2
    | succ j =>
      rw [Nat.add_comm j 1,run_add] at hz
      rw [Nat.testBit_succ,Nat.add_comm j 1,run_add]
      exact observed j (by simpa using hj) hz

theorem Cycles.after (cyc : Cycles x i w) :
    Cycles (run x w.length) i w := by
  have eq (t : Nat) : run (run x w.length) t i = run x t i := by
    rw [← run_add,Nat.add_comm,cyc.2 t (by omega)]
  refine ⟨fun j hj => (eq j).trans (cyc.1 j hj),?_⟩
  intro t ht
  rw [eq,eq,cyc.2 t ht]

theorem excludes_fixed (pos : 0<w.length)
    (go : ∀ {y i b}, Edge y b → Cycles y i w → Member y i n a →
      Member (run y w.length) i n a ∧ Response y i w q) :
    Absent n w a := by
  intro x i b edge cyc start
  have path (k : Nat) :
      Cycles (run x (w.length*k)) i w ∧ Member (run x (w.length*k)) i n a := by
    induction k with
    | zero => simpa [run] using And.intro cyc start
    | succ k ih =>
      rw [Nat.mul_succ,run_add]
      exact ⟨ih.1.after,(go (edge.after _) ih.1 ih.2).1⟩
  have report (t : Nat) (low : run x t i = false) :
      run x t (i+1) = q.testBit (t%w.length) := by
    have tick := path (t/w.length)
    have out := (go (edge.after _) tick.1 tick.2).2
    have obs := out (t%w.length) (Nat.mod_lt t pos)
    rw [← run_add,Nat.div_add_mod] at obs
    exact obs low
  apply no_pair edge pos cyc.2
  intro t ht
  by_cases eq : run x (t+w.length) (i-1) = run x t (i-1)
  · exact eq
  obtain ⟨low,ne⟩ := leak cyc.2 ht eq
  exact False.elim (ne (by
    rw [report _ low, report _ ((cyc.2 t ht).trans low),Nat.add_mod_right]))

theorem extend_ok (pos : 0<w.length) (depth : 0<n) (prior : Absent n w old) :
    Absent n w (extend n w old q d) := by
  let a := candidate n w old q d
  rw [extend]
  split
  · rename_i eq
    have fresh : Absent n w a := by
      apply excludes_fixed (q:=q) pos
      intro x i b edge cyc init
      have ready : Member x i n (sweep n old a w q).2 := by
        have hit : Member x i n (a &&& (sweep n old a w q).2) := by
          change a &&& (sweep n old a w q).2 = a at eq
          rwa [eq]
        rw [Member,Nat.testBit_and,Bool.and_eq_true] at hit
        exact hit.2
      rcases (sweep_ok depth cyc.1).2 ready with early | good
      · exact False.elim (prior (edge.after _) cyc.after early)
      exact good
    intro x i b edge cyc hit
    rw [Member,Nat.testBit_or,Bool.or_eq_true] at hit
    exact hit.elim (prior edge cyc) (fresh edge cyc)
  · exact @prior

theorem collect_ok (pos : 0<w.length) (depth : 0<n) (prior : Absent n w old)
    (rs : List (Nat × Nat)) : Absent n w (collect n w old rs) := by
  induction rs generalizing old with
  | nil => exact prior
  | cons r rs ih =>
    obtain ⟨q,d⟩ := r
    rw [collect]
    exact ih (extend_ok pos depth prior)

/-- A verified certificate rules out this entire infinite tail,
independently of the transient or the exterior. -/
theorem excludes {rs : List (Nat × Nat)} (pos : 0<w.length) (depth : 0<n)
    (complete : check n w rs) (edge : Edge x b) (cyc : Cycles x i w) : False := by
  have empty : Absent n w 0 := by
    intro x i b _ _ h
    simp [Member] at h
  have bad : Absent n w (collect n w 0 rs) := collect_ok pos depth empty rs
  unfold check at complete
  rw [complete] at bad
  exact bad edge cyc (by rw [Member,full_bit,decide_eq_true (short _ _ _)])

end Rule30.Center.Cycle
