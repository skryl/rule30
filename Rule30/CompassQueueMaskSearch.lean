import Rule30.CompassQueueMaskTrial

/-!
Executable search. For each length try the finite list of masks
and one full period of offsets. Stop at the first success. The
progression theorem proves that this loop always reaches a result.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Mask
open Pulse (Word)

def masks : Nat → List Word
  | 0 => [[]]
  | h+1 => (masks h).flatMap (fun w => [false::w,true::w])

theorem listed (w : Word) : w∈masks w.length := by
  induction w with
  | nil => simp [masks]
  | cons b w ih =>
    rw [List.length_cons,masks]
    exact List.mem_flatMap.mpr ⟨w,ih,by cases b <;> simp⟩

def batch (m r h : Nat) : List Trial :=
  (masks h).flatMap fun u =>
    (List.range (2^Degree.k (m*h) r*2)).map (fun a => ⟨u,a⟩)

theorem presentTrial (m r : Nat) (c : Trial) :
    c.shorten m r∈batch m r c.mask.length := by
  refine List.mem_flatMap.mpr ⟨c.mask,listed _,List.mem_map.mpr ⟨_,?_,rfl⟩⟩
  exact List.mem_range.mpr (Nat.mod_lt _ (Nat.mul_pos (Nat.two_pow_pos _) (by decide)))

def attempt (m r wait h : Nat) :=
  (batch m r h).find? (fun c => c.test m r wait)

theorem succeeds (m r wait : Nat) (p : 0<m) :
    ∃ h, (attempt m r wait h).isSome=true := by
  obtain ⟨c,d⟩ := Trial.possible m r wait p
  refine ⟨c.mask.length,?_⟩
  cases e : attempt m r wait c.mask.length with
  | some _ => rfl
  | none =>
    exact False.elim ((List.find?_eq_none.mp e _ (presentTrial m r c))
      ((Trial.exact ..).mpr (Trial.reduced d)))

/-- The existential witness is used solely to prove termination.
The computation increments the index, calling only the Boolean test. -/
def search (p : Nat → Bool) (a : Nat) (h : ∃ n, p n=true) (b : ∀ k<a, p k=false) :
    {n // p n=true} :=
  if e : p a=true then ⟨a,e⟩ else
    search p (a+1) h (by
      intro k u
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ u) with z|z
      · rw [z];exact Bool.eq_false_iff.mpr e
      exact b k z)
termination_by Classical.choose h-a
decreasing_by
  have v := Classical.choose_spec h
  have u : a≤Classical.choose h := by
    apply Nat.le_of_not_lt
    intro g
    exact Bool.false_ne_true ((b _ g).symm.trans v)
  have w : a≠Classical.choose h := by
    intro z
    rw [z] at e
    contradiction
  omega

def plan (m r wait : Nat) (p : 0<m) : Trial :=
  let h := search (fun i => (attempt m r wait i).isSome) 0 (succeeds m r wait p) (by omega)
  (attempt m r wait h.val).get h.property

theorem works (m r wait : Nat) (p : 0<m) : (plan m r wait p).valid m r wait := by
  let h := search (fun i => (attempt m r wait i).isSome) 0 (succeeds m r wait p) (by omega)
  apply (Trial.exact ..).mp
  have e : attempt m r wait h.val=some (plan m r wait p) := (Option.some_get h.property).symm
  exact List.find?_some (p:=fun c : Trial => c.test m r wait) e

end Rule30.Rotor.Front.Pair.Compass.Queue.Mask
