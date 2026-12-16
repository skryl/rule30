import Rule30.DoubleRelayBobbinTrackHeddleSettle

/-! Projection to sites two and three, including the return bit. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Heddle.Settle
open Center.Reverse (word short)
open Center.Masks (zeroes zeroes_bit)
set_option Elab.async false

variable {x : Row} {s : Stage} {i n : Nat}

private theorem required (k : Nat) (l : k<16) (v : Bool) (y : Row)
    (h : (wanted k v).testBit (word y 1 16)=true) : y (1+↑k)=v := by
  cases v
  · rw [wanted,if_neg (by decide),zeroes_bit l (short ..),Center.word_bit _ _ l] at h
    simpa using h
  rw [wanted,if_pos rfl,high_bit _ l] at h
  exact h

private theorem here (h : Ready x)
    (e : (windows s i n).testBit (word (run x i) 1 16)=true)
    (t : Nat) (l : i≤t) (u : t<i+n) :
    run x t 2=(reg s).testBit t ∧
    (s≠.held → t<11 → run x t 3=(wire s).testBit t) := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rw [windows,Nat.testBit_and,Bool.and_eq_true] at e
    rcases Nat.eq_or_lt_of_le l with rfl|b
    · have g := e.1
      rw [fits,Nat.testBit_and,Bool.and_eq_true] at g
      refine ⟨required 1 (by decide) _ _ g.1,?_⟩
      intro f a
      have z := g.2
      rw [if_neg (by simp [f,show i≠11 by omega])] at z
      exact required 2 (by decide) _ _ z
    exact ih (i:=i+1) (one (h.always i) (by omega) e.2) (by omega) (by omega)

def Profile (x : Row) (n : Nat) (s : Stage) :=
  ∀ t, t<12 → run x (11*n+t) 2=(reg s).testBit t ∧
    (s≠.held → t<11 → run x (11*n+t) 3=(wire s).testBit t)

/-- From round eight, the uninterrupted site-two trace is completely
described by the position of the single possible low-to-high change. -/
theorem survey (h : Ready x) (l : 8≤n) :
    ∃ s, Profile x n s ∧ (choice s).testBit (word (run x (11*n)) 1 16)=true := by
  have v := (opened (h.returning (n-8))).2
  rw [←run_add,show 11*(n-8)+88=11*n by omega,views,Nat.testBit_or,Nat.testBit_or,
    Bool.or_eq_true,Bool.or_eq_true] at v
  have e : ∃s, (opening s).testBit (word (run x (11*n)) 1 16)=true := by
    rcases v with (g|g)|g
    · exact ⟨.wait,g⟩
    · exact ⟨.rise,g⟩
    exact ⟨.held,g⟩
  obtain ⟨s,g⟩ := e
  rw [opening,Nat.testBit_and,Bool.and_eq_true] at g
  refine ⟨s,?_,g.1⟩
  intro t u
  rw [run_add]
  exact here (h.returning n) g.2 _ (Nat.zero_le _) u

theorem profile (h : Ready x) (l : 8≤n) : ∃ s, Profile x n s := by
  obtain ⟨s,g,_⟩ := survey h l
  exact ⟨s,g⟩

/-- A low remains low precisely when site 3 is low five ticks later.
One tick after that, the register itself has written the decision. -/
theorem predict (h : Ready x) (l : 8≤n) (g : run x (11*n) 2=false) :
    run x (11*(n+1)) 2=run x (11*n+5) 3 ∧
    run x (11*(n+1)) 2= !run x (11*n+6) 2 := by
  obtain ⟨s,f⟩ := profile h l
  rw [show 11*(n+1)=11*n+11 by omega,(f 11 (by decide)).1,(f 6 (by decide)).1]
  have z := (f 0 (by decide)).1
  rw [Nat.add_zero,g] at z
  cases s
  · rw [(f 5 (by decide)).2 (by decide) (by decide)]
    decide
  · rw [(f 5 (by decide)).2 (by decide) (by decide)]
    decide
  contradiction

end Rule30.DoubleRelay.Bobbin.Track.Heddle.Settle
