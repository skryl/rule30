import Rule30.CompassBellAperturePrefix

/-!
The 12-site period of the T=3 wall transports an aperture report
through ten passes, independently of the tape beyond the two tested
sites. A stack of these periods delays the first physical report
by exactly 30 ticks per period.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Aperture

namespace Delay

private theorem repeatPair : pair 3 13=pair 3 1 := by
  have check : ∀ i : Fin 3, pair 3 13 i=pair 3 1 i := by decide +kernel
  funext t
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases h : t<3
    · exact check ⟨t,h⟩
    rw [show t=t-3+3 by omega,return_pair _ _ _ (by decide),return_pair _ _ _ (by decide)]
    exact ih _ (by omega)

theorem copies : Copies 3 12 := by
  intro i
  cases i with
  | zero => decide +kernel
  | succ i =>
    have q : pair 3 (i+1+12)=pair 3 (i+1) := by
      induction i with
      | zero => exact repeatPair
      | succ i ih =>
        rw [show i+1+1+12=i+1+12+1 by omega]
        exact congrArg (fun f : Nat → Duo => fun t =>
          (localRule (f (t+1)).1 (f t).1 (f t).2,(f t).1)) ih
    rw [wall,wall,q]

theorem block (w : Tape) : Matches (pad 3 12 w) 12 0xc87 := by
  have h : ∀ i : Fin 12, wall 3 0 (12-1-i.val)=(0xc87:Nat).testBit i := by decide +kernel
  intro i a
  rw [pad_low 3 12 w a]
  exact h ⟨i,a⟩

theorem safe (w : Tape) : ¬Test (pad 3 12 w) := by
  rw [(block w).test (by decide)]
  decide

theorem extend {w : Tape} (g : Test w) : Matches (pad 3 12 w) 14 0xc87 := by
  intro i a
  by_cases h : i<12
  · exact block w i h
  rcases (by omega : i=12+0 ∨ i=12+1) with rfl|rfl
  · rw [pad_high]
    exact g.1
  rw [pad_high]
  exact g.2

private def Sends (m x n : Nat) := ∀ w, Matches w m x → Begins 3 w n

private theorem before {m x n : Nat} (k y : Nat) (c : k≤m) (b : x<2^m)
    (off : ¬ (x.testBit 0=false ∧ x.testBit 1=false)) (d : 2≤m)
    (check : ∀ j : Fin (2^3), next 3 (2^m*j.val+x)%2^k=y)
    (a : Sends k y n) : Sends m x (n+1) := by
  intro w h
  apply Begins.cons (fun q => off ((h.test d).mp q))
  exact a _ (h.step b c check)

private theorem last : Sends 11 0x387 7 := by
  apply before 10 0x107  (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  apply before 9  0x147  (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  apply before 9  0x1e7  (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  apply before 7  0x77   (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  apply before 6  0xd    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  apply before 5  0x12   (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  apply before 4  0x4    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  intro w h
  refine ⟨fun k a => by omega,?_⟩
  rw [word,h.test (by decide)]
  decide

private theorem sends : Sends 14 0xc87 10 := by
  apply before 13 0x1887 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  apply before 11 0x687  (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  apply before 11 0x387  (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  exact last

/-- Raising just bit nine of a period starts a report on pass eight.
The low pair starts at 11 on both symbols. -/
theorem raised {w : Tape} (a : Matches w 12 0xe87) : Begins 3 w 8 :=
  before 11 0x387 (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) last w a

theorem transfer {w : Tape} (g : Test w) : Begins 3 (pad 3 12 w) 10 :=
  sends _ (extend g)

theorem delayed {w : Tape} {k : Nat} (q : Begins 3 w k) :
    Begins 3 (pad 3 12 w) (k+10) := by
  apply (copies.waits (by decide) safe q.1).append
  rw [copies.commutes (by decide) q.1]
  exact transfer q.2

def line (w : Tape) : Nat → Tape
  | 0 => w
  | d+1 => pad 3 12 (line w d)

theorem delivers {w : Tape} {k : Nat} (q : Begins 3 w k) (d : Nat) :
    Begins 3 (line w d) (k+10*d) := by
  induction d with
  | zero => simpa [line]
  | succ d ih => rw [line,Nat.mul_succ,←Nat.add_assoc]; exact delayed ih

theorem first {w : Tape} {k : Nat} (q : Begins 3 w k) (d : Nat) :
    First (board 3 (line w d)) (3*k+30*d+1) := by
  rw [show 3*k+30*d+1=3*(k+10*d)+1 by omega]
  exact (delivers q d).first (by decide)

theorem silent {w : Tape} (q : ¬∃ t, Heard (board 3 w) t) (d : Nat) :
    ¬∃ t, Heard (board 3 (line w d)) t := by
  induction d with
  | zero => exact q
  | succ d ih =>
    rw [correct _ _ (by decide)] at ih ⊢
    rintro ⟨n,g⟩
    have wait : Waiting 3 (line w d) n := fun k _ h => ih ⟨k,h⟩
    rw [line,copies.commutes (by decide) wait] at g
    exact safe _ g

theorem correct_line (w : Tape) (d : Nat) :
    (∃ t, Heard (board 3 (line w d)) t) ↔ ∃ t, Heard (board 3 w) t := by
  constructor
  · intro h
    exact Classical.byContradiction (fun q => silent q d h)
  rw [correct _ _ (by decide)]
  intro g
  obtain ⟨k,h⟩ := earliest g
  exact ⟨_,(first h d).1⟩

end Delay
end Rule30.Rotor.Front.Pair.Compass.Bell.Aperture
