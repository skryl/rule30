import Rule30.CanalClimbRequest

/-! Finite checks for a list of addresses. No infinite half-line
comparison is needed when searching for a plan. -/
namespace Rule30.CanalClimb.Choice
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open QueueVeto.Contact
open CanalClimb.Return

def same (k m : Nat) (d : Int) :=
  (List.range d.toNat).all fun i => stock k (↑i+1)==stock m (↑i+1)

def accepts (m : Nat) : Int → List Nat → Bool
  | d,[] => decide (d<pin m)
  | d,i::l => decide (d<pin i) && same i m d && accepts m (pin i) l

theorem compare (k m : Nat) (d : Int) : same k m d=true ↔ Agree k m d := by
  simp only [same,List.all_eq_true,List.mem_range,beq_iff_eq]
  constructor
  · intro f j l
    by_cases e : j≤0
    · exact west k m j e
    have s := f (j-1).toNat (by omega)
    rwa [show ↑(j-1).toNat+1=j by omega] at s
  intro f i h
  exact f _ (by omega)

theorem decision (m : Nat) (d : Int) (l : List Nat) :
    accepts m d l=true ↔ Plan m d l := by
  induction l generalizing d with
  | nil =>
    rw [accepts,decide_eq_true_eq]
    exact ⟨Plan.nil,Plan.last⟩
  | cons i l ih =>
    rw [accepts,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,compare,ih]
    constructor
    · exact fun ⟨⟨a,b⟩,c⟩ => .cons a b c
    intro h
    cases h with
    | cons a b c => exact ⟨⟨a,b⟩,c⟩

theorem search (count earliest : Nat) :
    ∃ m l, accepts m 0 l=true ∧ l.length=count ∧
      ∀ i∈l, earliest≤i ∧ i<m := by
  obtain ⟨m,l,p,e,w⟩ := available count earliest
  exact ⟨m,l,(decision _ _ _).mpr p,e,fun i q => ⟨w _ q,(p.bounds _ q).2⟩⟩

end Rule30.CanalClimb.Choice
