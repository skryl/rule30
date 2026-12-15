import Rule30.DoubleRelayBitsClock

/-!
A remaining height h in the interval 2 floor(w/2) < h ≤ 2w
selects a unique round w in the chain of binary prefixes.
-/
namespace Rule30.Two.RelayBits
namespace Stage

variable {d : Nat} {a : Stage}

def Later (a : Stage) := ∀ i j, a≠pair i j

theorem Later.raw (p : Later a) (d : Nat) :
    a.raw d=Ferry.Job.send a.left (span d-a.left) := by
  cases a <;> first | rfl | exact False.elim (p _ _ rfl)

theorem raw_size (d : Nat) (a : Stage) : (a.raw d).left=a.left := by cases a <;> rfl

theorem short (p : Legal d a) (h : Later a) : a.left<span d := by
  unfold span
  cases a
  case' pair x y => exact False.elim (h _ _ rfl)
  case' collect r u => change r+u+2=d at p;rw [left];omega
  case' done => change 0<d at p;rw [left];omega
  all_goals
    have l := Prefix.bounds p
    rw [left]
    rw [magnitude] at l
    omega

private theorem locate_correct (p : Legal d a) (q : Later a) : locate d a.left=a := by
  cases a
  case' pair x y => exact False.elim (q _ _ rfl)
  case' done => rfl
  case' collect r u =>
    change r+u+2=d at p
    simp only [locate,left];rw [if_neg (by omega),if_pos (by omega)]
    congr 1 <;> omega
  all_goals
    have bound := Prefix.bounds p
    simp only [locate]
    rw [Prefix.read p]
    case' l => rw [magnitude,left];omega
    case' u => rw [magnitude,left];omega
    rw [magnitude,left]
    rw [magnitude] at bound
    rw [if_neg (by omega),if_neg (by omega)]
    repeat' first | rw [if_pos (by omega)] | rw [if_neg (by omega)] | unfold entry
    congr 1 <;> omega

theorem recover (p : Legal d a) : decode (a.raw d)=a := by
  by_cases u : ∃ x y, a=pair x y
  · obtain ⟨x,y,rfl⟩ := u
    rw [raw,decode,inverse,inverse]
  have q : Later a := fun x y e => u ⟨x,y,e⟩
  have l := short p q
  rw [q.raw,decode,show (a.left+(span d-a.left))/3=d by unfold span at *;omega,locate_correct p q]

end Stage
end Rule30.Two.RelayBits
