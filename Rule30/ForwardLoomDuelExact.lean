import Rule30.ForwardLoomDuelArms

/-! One-cell intervention and nonregularity of the literal
chronological tape language seen by the fixed alarm. -/
namespace Rule30.SparseTag.Duel
open Rotor.Front.Pair.Compass.Queue.Flare
open ForwardLoom.Duel (Layout Outcome reading response finish arrive)
open Rotor.Front.Pair.Compass.Ring.Peak.Color (regular)

def lag (m n : Nat) :=
  15+finish (arm (size m n) m) (arm (size m n) n)

variable (m n : Nat) (b : Bool)

theorem duration :
    lag m n=15+(286*min (arm (size m n) m) (arm (size m n) n)+if m=n then 53 else 42) := by
  simp only [lag,ForwardLoom.Duel.finish,arrive,separate]

theorem time : markTime m n b=(plan m n b).ticks+lag m n := rfl

theorem physical (x : Row) (h : x (cell (size m n) m)=level (size m n) b) :
    Outcome (reading (arm (size m n) m) (arm (size m n) n) x) (lag m n) (m≠n ∨ b=true) := by
  have a : x (cell (size m n) m)=(plan m n b).sense ↔ b=true := by
    change x _=sense (size m n) ↔ _
    rw [h,level]
    cases b <;> cases sense (size m n) <;> decide
  rw [←a,←test m n b]
  exact response _ _ _

theorem heard : Outcome (opening m n b) (lag m n) (m≠n ∨ b=true) := by
  rw [factor]
  exact physical _ _ b _ (by rw [carrier,if_pos rfl])

theorem trial : Outcome (changed m n b) (lag m n) (m≠n ∨ b=false) := by
  rw [exchange]
  rw [show (b=false)=((!b)=true) by cases b <;> simp]
  exact heard m n (!b)

theorem tie :
    first (start m m true) (markTime m m true) ∧ ¬Rotor.Front.Pair.Compass.Queue.Flare.rings (changed m m true) ∧
      ¬Rotor.Front.Pair.Compass.Queue.Flare.rings (start m m false) ∧ first (changed m m false) (lag m m) :=
  ⟨(result m m true).1 (.inr rfl),(trial m m true).2 (by simp),
    (result m m false).2 (by simp),(trial m m false).1 (.inr rfl)⟩

theorem off (e : m≠n) :
    first (start m n b) (markTime m n b) ∧ first (changed m n b) (lag m n) :=
  ⟨(result m n b).1 (.inl e),(trial m n b).1 (.inl e)⟩

theorem notRegular {L : Bits → Prop}
    (labels : ∀ m n,L (raw m n false) ↔ m≠n) : ¬regular L := by
  rintro ⟨S,⟨states⟩,init,step,flag,ok⟩
  let pos (m : Nat) := (leftBlock false m).foldl step init
  have test (m n : Nat) : flag ((rightBlock n).foldl step (pos m))=true ↔ m≠n := by
    rw [show (rightBlock n).foldl step (pos m)=(raw m n false).foldl step init by
      rw [expanded,List.foldl_append],ok,labels]
  suffices states.size+1≤states.size by omega
  apply Rotor.Front.Pair.Compass.Triad.numbers (fun i => states.index (pos i)) _ _
    (fun i _ => states.below _)
  intro i j _ _ eq
  have e := states.distinct _ _ eq
  apply Classical.byContradiction
  intro h
  have a := (test i j).mpr h
  rw [e] at a
  exact (test j j).mp a rfl

theorem alarmNotRegular :
    ¬regular (fun w => Prefix.alarm.eventually (code.row w)) := by
  apply notRegular
  intro m n
  change Prefix.alarm.eventually (start m n false) ↔ _
  rw [exact,source]
  simp

end Rule30.SparseTag.Duel
