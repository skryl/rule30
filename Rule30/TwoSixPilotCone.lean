import Rule30.TwoSixPilotObserve

/-!
Backward demand for a claimed halting path. Only a successful
division asks for a new digit from the high side. A test always
needs the low digit. Multiplications and halt require no new digits.

An untrusted path can contain arbitrary values outside the resulting
prefixes. The checker proves only that its final label is reached,
not equality of every counter on the path.
-/
namespace Rule30.Two.Six.Pilot.Cone

variable {Q : Type} {k : Nat} {p : Q → Instr Q} {a b c : State Q}

def Near (k : Nat) (a b : State Q) :=
  a.pc=b.pc ∧ ∀ i<k, a.data i=b.data i

def need (p : Q → Instr Q) (a : State Q) (k : Nat) : Nat :=
  match p a.pc with
  | .decX _ _ => if a.data 0%2=0 then k+1 else max 1 k
  | .decY _ _ => if a.data 0%3=0 then k+1 else max 1 k
  | _ => k

theorem budget (p : Q → Instr Q) (a : State Q) (k : Nat) :
    k≤need p a k ∧ need p a k≤k+1 := by
  cases u : p a.pc <;> simp only [need,u] <;> try omega
  all_goals split <;> omega

theorem Near.refl (a : State Q) (k : Nat) : Near k a a := ⟨rfl,fun _ _ => rfl⟩

theorem Near.trans (h : Near k a b) (g : Near k b c) : Near k a c :=
  ⟨h.1.trans g.1,fun _ l => (h.2 _ l).trans (g.2 _ l)⟩

theorem Near.prev (h : Near k a b) (i : Nat) (l : i<k) :
    Six.prev a.data i=Six.prev b.data i := by
  cases i with
  | zero => rfl
  | succ i => exact h.2 _ (by omega)

theorem Near.step (h : Near (need p b k) a b) :
    Near k (next p a) (next p b) := by
  have g := (budget p b k).1
  have e : Near k a b := ⟨h.1,fun _ l => h.2 _ (Nat.lt_of_lt_of_le l g)⟩
  simp only [Near,next,e.1]
  cases u : p b.pc with
  | halt =>
    exact ⟨rfl,fun i l => e.2 _ l⟩
  | incX q =>
    refine ⟨rfl,fun i l => ?_⟩
    simp only [select,update,gate,e.2 i l,e.prev i l]
  | incY q =>
    refine ⟨rfl,fun i l => ?_⟩
    simp only [select,update,gate,e.2 i l,e.prev i l]
  | decX n z =>
    have r : 0<need p b k := by simp only [need,u];split <;> omega
    simp only [h.2 0 r,select,true_and]
    intro i l
    split
    · rename_i d
      have y : i+1<need p b k := by rw [need,u];simp only [if_pos d];omega
      simp only [update,gate,e.2 i l,h.2 _ y]
    exact e.2 i l
  | decY n z =>
    have r : 0<need p b k := by simp only [need,u];split <;> omega
    simp only [h.2 0 r,select,true_and]
    intro i l
    split
    · rename_i d
      have y : i+1<need p b k := by rw [need,u];simp only [if_pos d];omega
      simp only [update,gate,e.2 i l,h.2 _ y]
    exact e.2 i l

variable [DecidableEq Q]

def agrees (k : Nat) (a b : State Q) :=
  decide (a.pc=b.pc) && (List.range k).all (fun i => decide (a.data i=b.data i))

theorem agrees_iff (k : Nat) (a b : State Q) : agrees k a b=true ↔ Near k a b := by
  simp only [agrees,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range,Near]

def check (p : Q → Instr Q) (a : State Q) : List (State Q) → Option Nat
  | [] => if p a.pc=.halt then some 0 else none
  | b::xs =>
    match check p b xs with
    | none => none
    | some k => if agrees k (next p a) b then some (need p a k) else none

def accepts (p : Q → Instr Q) (a : State Q) : List (State Q) → Bool
  | [] => false
  | b::xs =>
    match check p b xs with
    | none => false
    | some k => agrees k a b

theorem sound {xs : List (State Q)} (h : check p b xs=some k) (g : Near k a b) :
    done p (iterateSource (next p) a xs.length) := by
  induction xs generalizing k a b with
  | nil =>
    rw [check] at h
    split at h
    next e => exact (congrArg p g.1).trans e
    contradiction
  | cons c xs ih =>
    rw [check] at h
    split at h
    · contradiction
    next j f =>
      split at h
      next t =>
        injection h with e
        subst k
        exact ih f (g.step.trans ((agrees_iff ..).mp t))
      contradiction

theorem accepted {xs : List (State Q)} (h : accepts p a xs=true) :
    Halts (next p) (done p) a := by
  cases xs with
  | nil => contradiction
  | cons b xs =>
    rw [accepts] at h
    split at h
    · contradiction
    next k e => exact ⟨xs.length,sound e ((agrees_iff ..).mp h)⟩

theorem bound {xs : List (State Q)} (h : check p a xs=some k) : k≤xs.length := by
  induction xs generalizing k a with
  | nil => rw [check] at h; split at h <;> simp_all
  | cons b xs ih =>
    rw [check] at h
    split at h
    · contradiction
    next j f =>
      split at h
      next t =>
        injection h with e
        subst k
        exact Nat.le_trans (budget _ _ _).2 (Nat.succ_le_succ (ih f))
      contradiction

end Rule30.Two.Six.Pilot.Cone
