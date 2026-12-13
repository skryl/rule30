import Rule30.Plan.Pass

/-!
A source-side benchmark that retains arbitrary ordered data and grows
forever. This is a theorem about the tag system. A Rule 30 implementation
would still need to realize its passes.
-/
namespace Rule30.Plan.Growth
open CTS

/-- Encode 0 by 100 and 1 by 010. -/
def encode : List Bool → List Bool
  | [] => []
  | b :: w => (!b) :: b :: false :: encode w

/-- The Thue–Morse substitution, 0 ↦ 01 and 1 ↦ 10. -/
def expand : List Bool → List Bool
  | [] => []
  | b :: w => b :: (!b) :: expand w

def program : Target where
  prog := ⟨3, by decide, fun i =>
    if i.val = 0 then encode [false,true]
    else if i.val = 1 then encode [true,false] else []⟩
  mark := ⟨2, by decide⟩
  width := 6
  expands := by decide
  fits := by
    intro i
    dsimp
    split
    · decide
    · split <;> decide

private def flat (w : List Bool) : program.Frame :=
  ⟨⟨0, by decide⟩, (encode w).map some⟩

private theorem source_flat (w : List Bool) :
    program.source (flat w) = initial program.prog (encode w) := by
  simp [Target.source, flat, initial, erase]
  exact List.filterMap_some

private theorem scan (w : List Bool) :
    program.source (program.advance (flat w)) = initial program.prog (encode (expand w)) ∧
    ¬ program.reports (flat w) := by
  induction w with
  | nil => exact ⟨rfl, by unfold Target.reports; decide⟩
  | cons b w ih =>
    simp only [Target.source, Target.advance, Target.reports, flat, initial, Config.mk.injEq,
      encode, expand, List.map_cons, Target.scan, Target.sees] at ih ⊢
    obtain ⟨⟨phase, tape⟩, quiet⟩ := ih
    cases b <;> refine ⟨⟨phase, ?_⟩, quiet⟩ <;>
      simp [erase, pack, Target.emit, Target.inc, program, encode, List.filterMap_replicate] at tape ⊢ <;>
      exact tape

/-- A pass on a tape with arbitrary gaps has the same logical behavior. -/
theorem step {s : program.Frame} {w : List Bool}
    (h : program.source s = initial program.prog (encode w)) :
    program.source (program.advance s) = initial program.prog (encode (expand w)) ∧
    ¬ program.reports s := by
  have a := program.pass_spec s
  have b := program.pass_spec (flat w)
  rw [h] at a
  rw [source_flat] at b
  obtain ⟨next, silent⟩ := scan w
  exact ⟨a.1.symm.trans (b.1.trans next), fun hit => silent (b.2.mpr (a.2.mp hit))⟩

def frame (w : List Bool) := iterateSource program.advance (program.start (encode w))

theorem behavior (w : List Bool) (n : Nat) :
    program.source (frame w n) =
      initial program.prog (encode (iterateSource expand w n)) ∧
    ¬ program.reports (frame w n) := by
  have aux (s : program.Frame) (u : List Bool)
      (h : program.source s = initial program.prog (encode u)) :
      program.source (iterateSource program.advance s n) =
        initial program.prog (encode (iterateSource expand u n)) ∧
      ¬ program.reports (iterateSource program.advance s n) := by
    induction n generalizing s u with
    | zero => exact ⟨h, (step h).2⟩
    | succ n ih => exact ih _ _ (step h).1
  exact aux _ _ (program.source_start _)

private theorem length_encode (w : List Bool) : (encode w).length = 3*w.length := by
  induction w <;> simp_all [encode] <;> omega

private theorem length_expand (w : List Bool) : (expand w).length = 2*w.length := by
  induction w <;> simp_all [expand] <;> omega

theorem growth (w : List Bool) (n : Nat) :
    (program.source (frame w n)).tape.length = 3 * (w.length * 2^n) := by
  rw [(behavior w n).1]
  simp only [initial, length_encode]
  congr 1
  induction n generalizing w with
  | zero => simp [iterateSource]
  | succ n ih =>
    rw [iterateSource, ih, length_expand, Nat.pow_succ]
    ac_rfl

def decode : List Bool → List Bool
  | _ :: b :: _ :: u => b :: decode u
  | _ => []

def unpair : List Bool → List Bool
  | b :: _ :: u => b :: unpair u
  | _ => []

@[simp] private theorem decode_encode (w : List Bool) : decode (encode w) = w := by
  induction w <;> simp_all [encode, decode]

@[simp] private theorem unpair_expand (w : List Bool) : unpair (expand w) = w := by
  induction w <;> simp_all [expand, unpair]

def recover : Nat → List Bool → List Bool
  | 0, w => w
  | n+1, w => unpair (recover n w)

/-- Decode the original input at every checkpoint, for every input length. -/
theorem memory (w : List Bool) (n : Nat) :
    recover n (decode (program.source (frame w n)).tape) = w := by
  rw [(behavior w n).1]
  simp only [initial, decode_encode]
  induction n generalizing w with
  | zero => rfl
  | succ n ih => rw [iterateSource, recover, ih, unpair_expand]

end Rule30.Plan.Growth
