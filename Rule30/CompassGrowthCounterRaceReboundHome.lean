import Rule30.CompassGrowthCounterRaceReboundPass

/-!
Return west over the freshly credited amount. The X zero
departs for the original Y test. Both the observer position
and the wave invariant agree with the smaller input.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Rebound

structure BackAt (r : Record) (t m i : Nat) : Prop where
  positive : 0<m
  bound : i≤m/3
  seen : Seen r (t+home m i) (back m i) (west m i)
  wave : Front m (home m i) (r.rowAt (t+home m i))

variable {r : Record} {m t i : Nat}

theorem BackAt.pay (v : BackAt r t m i) (l : i<m/3) :
    Seen r (t+home m i+1) (refill m i) (west m i-1) :=
  v.seen.step (fun h => by cases h) (paid l) (toward _ l)

theorem BackAt.next (v : BackAt r t m i) (l : i<m/3) : BackAt r t m (i+1) := by
  have e : t+home m (i+1)=t+home m i+858 := by rw [←homeStep,Nat.add_assoc]
  refine ⟨v.positive,l,?_,?_⟩
  · rw [e,show t+home m i+858=t+home m i+1+857 by omega]
    exact (v.pay l).step (fun h => by cases h) (filled _ _) (Rebound.pay ..)
  rw [e,Record.later v.seen.started]
  exact v.wave.carry (homeStep _ _)

theorem DebitAt.returns (v : DebitAt r t m m) (l : i≤m/3) : BackAt r t m i := by
  induction i with
  | zero => exact ⟨v.active,l,v.correction.1,v.correction.2⟩
  | succ i ih => exact (ih (by omega)).next l

theorem DebitAt.smaller (v : DebitAt r t m m) : Pass r (t+Rebound.next m) (m/3) := by
  have u := v.returns (Nat.le_refl _)
  have e : t+Rebound.next m+25=t+home m (m/3)+1 := by rw [Nat.add_assoc,Nat.add_assoc,homeEnd]
  constructor
  · rw [e]
    exact u.seen.step (fun h => by cases h) (again _) (arrive ..)
  rw [e,Record.later u.seen.started]
  exact Front.shrink (u.wave.carry (homeEnd _))

theorem Pass.smaller (v : Pass r t m) (h : 0<m) : Pass r (t+Rebound.next m) (m/3) :=
  (v.scans h (Nat.le_refl _)).smaller

theorem Pass.returning (v : Pass r t m) (h : 0<m) (l : i≤m/3) : BackAt r t m i :=
  (v.scans h (Nat.le_refl _)).returns l

def quotient (m : Nat) : Nat → Nat
  | 0 => m
  | j+1 => quotient m j/3

def time (m j : Nat) := 858*(m-quotient m j)

theorem quotient_le (m j : Nat) : quotient m j≤m := by
  induction j with
  | zero => exact Nat.le_refl _
  | succ j ih => rw [quotient];omega

theorem quotient_eq (m j : Nat) : quotient m j=m/3^j := by
  induction j with
  | zero => simp [quotient]
  | succ j ih => rw [quotient,ih,Nat.div_div_eq_div_mul,Nat.pow_succ]

theorem date (m j : Nat) : time m j+next (quotient m j)=time m (j+1) := by
  have u := quotient_le m j
  unfold time next
  rw [quotient]
  omega

theorem Pass.recur (v : Pass r t m) (j : Nat) (l : 0<quotient m j) :
    Pass r (t+time m j) (quotient m j) := by
  induction j with
  | zero => simpa [time,quotient] using v
  | succ j ih =>
    rw [←date,←Nat.add_assoc,quotient]
    rw [quotient] at l
    exact (ih (by omega)).smaller (by omega)

theorem Pass.ends (v : Pass r t m) : Seen r (t+limit m) (halt 0) 0 := by
  induction m using Nat.strongRecOn generalizing t with
  | ind m ih =>
    by_cases b : m=0
    · subst m;exact v.stop
    have g := ih (m/3) (by omega) (v.smaller (by omega))
    rwa [show t+Rebound.next m+limit (m/3)=t+limit m by unfold next limit;omega] at g

theorem rounds (m j : Nat) (l : 0<m/3^j) :
    Pass (input 0 m) (858*(m-m/3^j)) (m/3^j) := by
  have g := (initial m).recur j (by rw [quotient_eq];exact l)
  rwa [Nat.zero_add,time,quotient_eq] at g

theorem full (m : Nat) : Seen (input 0 m) (limit m) (halt 0) 0 := by
  simpa using (initial m).ends

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Rebound
