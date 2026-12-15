import Rule30.DoubleRelayAlternateEdit

/-!
Choose W = 0^(m+1) and V = 0^n 1. The first high after the
older waiting 1 then marks the end of exactly one returned word.
The interval alternates forever by 6566*(m+1) ordinary ticks.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Serial.Alternate

def spaced (m n : Nat) : Data :=
  ⟨List.replicate (m+1) false,List.replicate n false,by simp⟩
def wait (m n : Nat) (b : Bool) := if b then m+1+n else n
def lead (m n k : Nat) := seenTime (k*turns (spaced m n)+1)
def hit (m n : Nat) (b : Bool) (k : Nat) := lead m n k+6566*(wait m n (swap b k)+1)

theorem pattern (m n : Nat) (b : Bool) (i : Nat) (l : i≤wait m n b) :
    (block (spaced m n) b)[i]?=some (decide (i=wait m n b)) := by
  have aux (j : Nat) (u : j≤n) :
      (List.replicate n false++[true])[j]?=some (decide (j=n)) := by
    rw [List.getElem?_append,List.length_replicate]
    by_cases e : j=n
    · subst j;simp
    rw [if_pos (by omega),List.getElem?_replicate,if_pos (by omega)]
    simp [e]
  cases b
  · exact aux i l
  change (List.replicate (m+1) false++(List.replicate n false++[true]))[i]?=
    some (decide (i=m+1+n))
  rw [List.getElem?_append,List.length_replicate]
  by_cases e : i<m+1
  · rw [if_pos e,List.getElem?_replicate,if_pos e]
    simp [show i≠m+1+n by omega]
  change i≤m+1+n at l
  rw [if_neg e,aux _ (by omega)]
  simp [show (i-(m+1)=n) ↔ i=m+1+n by omega]

theorem admissible (m n : Nat) : Good (spaced m n) := by
  rw [Good,show (spaced m n).v.length=n by simp [spaced],
    pattern m n true n (by simp [wait])]
  simp [wait]

theorem starts (m n : Nat) (b : Bool) (k : Nat) :
    reports true (run (input (spaced m n) b) (lead m n k)) := by
  rw [heads _ (admissible _ _)]
  exact ⟨_,rfl,by rw [(segment _ _ _ _ (by unfold turns;omega)).2,tape];rfl⟩

theorem atOffset (m n : Nat) (b : Bool) (k i : Nat) (l : i≤wait m n (swap b k)) :
    let d := spaced m n
    reports true (run (input d b) (seenTime (k*turns d+(i+2)))) ↔ i=wait m n (swap b k) := by
  have z : i≤span (spaced m n) := by
    simp [wait] at l
    simp [span,spaced]
    split at l <;> omega
  have u : i<(block (spaced m n) (swap b k)).length := by
    rw [size]
    cases e : swap b k <;> simp [e,wait,span,spaced] at l ⊢ <;> omega
  have e := pattern m n (swap b k) i l
  have h := payload (spaced m n) b k i u
  rw [←List.getElem?_eq_getElem u,e] at h
  dsimp only
  rw [heads _ (admissible _ _)]
  constructor
  · rintro ⟨j,g,v⟩
    unfold seenTime at g
    have f : j=k*turns (spaced m n)+(i+2) := by omega
    subst j
    rw [h] at v
    exact of_decide_eq_true (Option.some.inj v)
  intro g
  exact ⟨_,rfl,by rw [h,decide_eq_true g]⟩

theorem gap (m n : Nat) (b : Bool) (k : Nat) :
    let x := input (spaced m n) b
    reports true (run x (lead m n k)) ∧
    reports true (run x (hit m n b k)) ∧
    ∀ t, lead m n k<t → t<hit m n b k → ¬reports true (run x t) := by
  have e : hit m n b k=seenTime (k*turns (spaced m n)+(wait m n (swap b k)+2)) := by
    unfold hit lead seenTime;omega
  refine ⟨starts _ _ _ _,by rw [e];exact (atOffset _ _ _ _ _ (Nat.le_refl _)).mpr rfl,?_⟩
  intro t l u v
  have f := (heads _ (admissible _ _) _ _ _).mp v
  obtain ⟨j,rfl,_⟩ := f
  rw [e] at u
  unfold lead seenTime at l
  unfold seenTime at u
  let i := j-(k*turns (spaced m n)+2)
  have p : j=k*turns (spaced m n)+(i+2) := by unfold i;omega
  rw [p] at v
  have r := (atOffset m n b k i (by unfold i;omega)).mp v
  unfold i at r;omega

theorem alternating (m n k : Nat) :
    hit m n true (2*k)=lead m n (2*k)+6566*(m+n+2) ∧
      hit m n true (2*k+1)=lead m n (2*k+1)+6566*(n+1) := by
  simp [hit,wait,swap]
  omega

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Serial.Alternate
