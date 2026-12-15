import Rule30.WatchHeadCanalCounterpointWindow

/-! Each of the eight later assignments fits the unrestricted
east hypothesis. The early six bits are numbered from the west
end of the score only by their order in the word. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Counterpoint

private def nextPair (u : Nat) : Stage :=
  ⟨336,[(4373,u.testBit 2),(4371,u.testBit 1)]⟩
private def last (u : Nat) : Stage := ⟨96,[(4467,u.testBit 0)]⟩

private theorem formed (u : Nat) :
    late u=opening (u >>> 3)++[nextPair u,last u] := by
  simp only [opening,late,List.take_succ_cons,List.take_zero,List.cons_append,
    List.nil_append,Nat.testBit_shiftLeft,Nat.testBit_shiftRight,nextPair,last]
  rfl

private def endPair (n u : Nat) (x : Row) :=
  play (site n) [nextPair u,last u] x

private theorem before (n u : Nat) (x : Row) (t : Nat) (h : t<336) :
    endPair n u x t=run x t := by
  rw [endPair,play,if_pos (by exact h)]

private theorem starts (n u : Nat) (x : Row) (i : Int) (h : i≤site n+4371) :
    endPair n u x 336 i=run x 336 i := by
  simp only [endPair,nextPair,last,play,replace,show ¬336<336 by omega,if_false,
    Nat.sub_self,show 0<96 by decide,if_true]
  rw [run,trial,if_neg (by omega),trial,if_neg (by omega)]

private theorem continues (n u : Nat) (x : Row) (t : Nat) (h : 336≤t)
    (i : Int) (g : i≤site n+4371) :
    endPair n u x (t+1) i=Rule30.step (endPair n u x t) i := by
  simp only [endPair,nextPair,last,play,
    if_neg (show ¬t+1<336 by omega),if_neg (show ¬t<336 by omega)]
  by_cases r : t+1-336<96
  · rw [if_pos r,if_pos (by omega),show t+1-336=t-336+1 by omega,run]
  rw [if_neg r]
  by_cases a : t+1-336=96
  · rw [if_pos (by omega),a,Nat.sub_self,run,replace,replace,trial,if_neg (by omega),
      show t-336=95 by omega]
    rfl
  rw [if_neg (by omega),show t+1-336-96=t-336-96+1 by omega,run]

private def elapsed : List Stage → Nat
  | [] => 0
  | a::p => a.gap+elapsed p

private theorem joined (b : Int) (p r : List Stage) (x : Row) (i : Nat) :
    play b (p++r) x (elapsed p+i)=play b r (play b p x (elapsed p)) i := by
  induction p generalizing x with
  | nil => rw [elapsed,List.nil_append,Nat.zero_add,play,run]
  | cons a p ih =>
    rw [List.cons_append,elapsed,play,if_neg (by omega),Nat.add_assoc,Nat.add_sub_cancel_left,
      ih,play,if_neg (by omega),Nat.add_sub_cancel_left]

private theorem preceding (b : Int) (p r : List Stage) (x : Row) (i : Nat) (l : i<elapsed p) :
    play b (p++r) x i=play b p x i := by
  induction p generalizing x i with
  | nil => rw [elapsed] at l;omega
  | cons a p ih =>
    rw [elapsed] at l
    rw [List.cons_append,play,play]
    split
    · rfl
    exact ih _ _ (by omega)

variable (n u : Nat)

private theorem arrived (j : Nat) :
    longRun n u (118+j)=endPair n u (preview n (u >>> 3) 118) j := by
  rw [longRun,formed]
  exact joined _ _ _ _ _

private theorem baseAt (j : Nat) :
    preview n (u >>> 3) (118+j)=run (preview n (u >>> 3) 118) j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [←Nat.add_assoc,previewStep _ _ _ (by omega),ih,run]

theorem part : Tail n (u >>> 3) (longRun n u) := by
  refine ⟨?_,?_,?_⟩
  · intro t e
    by_cases w : t<118
    · rw [longRun,formed]
      exact preceding _ _ _ _ _ w
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt w)
    rw [arrived,baseAt,before _ _ _ _ (by omega)]
  · intro i l
    rw [show 454=118+336 by decide,arrived,baseAt]
    exact starts _ _ _ _ l
  intro t l i g
  have a : t=118+(t-118) := by omega
  rw [a,Nat.add_assoc,arrived,arrived]
  exact continues _ _ _ _ (by omega) _ g

theorem longVeto (l : u<512) (a : u≠91) : Prime.Wire.regular n (longRun n u) := by
  by_cases h : continueWith (u >>> 3)
  · exact (checked (finalCheck u h) _).1.absent (by simp only [secondCase,beq_eq_false_iff_ne.mpr a])
  apply (part n u).mute _ h
  rw [Nat.shiftRight_eq_div_pow,show 2^3=8 by decide]
  omega

theorem shortVeto (l : u<4) (a : u≠3) : Prime.Wire.regular n (shortRun n u) := by
  apply (checked (shortCheck ⟨u,l⟩) (site n)).1.absent
  change (firstCase u).send=false
  rcases (show u=0 ∨ u=1 ∨ u=2 by omega) with rfl|rfl|rfl <;> rfl

theorem longReal : longRun n 91=run (board n true false) :=
  (checked (original true false) (site n)).2 rfl

theorem shortReal : shortRun n 3=run (board n false true) :=
  (checked (original false true) (site n)).2 rfl

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Counterpoint
