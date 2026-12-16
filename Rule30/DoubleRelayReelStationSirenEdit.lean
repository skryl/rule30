import Rule30.DoubleRelayReelStationSirenCourse

/-! Exactly the indicated single-cell faults account for every departure
from the Rule 30 transition. Each affected row would have carried 0110,
and a second, earlier copy is present even in the damaged history. -/
namespace Rule30.DoubleRelay.Reel.Station.Siren
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

variable {x : Row} {i n t : Nat} {f : Faults}

theorem origin (x : Row) (f : Faults) (n : Nat) : course x f n 0=x := by
  rw [course,if_pos (by have := length (f n);omega)]
  cases f n <;> rfl

theorem segment (x : Row) (l : t≤span (f n)) :
    course x f 0 (date f n+t)=attempt (stage x f n) (f n) t := by
  rw [later]
  rcases Nat.eq_or_lt_of_le l with rfl|e
  · rw [←Nat.add_zero (span (f n)),boundary,continued,origin,run]
  rw [course,if_pos e]

private theorem delta (x : Row) (b : Bool) (t : Nat) (j : Int) :
    attempt x b (t+1) j≠step (attempt x b t) j ↔ t=101 ∧ b=true ∧ j= -43 := by
  cases b
  · simp [attempt,run]
  simp only [attempt,if_true,trial]
  by_cases l : t+1<102
  · rw [if_pos l,if_pos (by omega),run]
    simp [show t≠101 by omega]
  rw [if_neg l]
  by_cases a : t<102
  · rw [if_pos a,show t=101 by omega]
    simpa only [Nat.reduceAdd,Nat.sub_self,run,true_and] using only x j
  rw [if_neg a,show t+1-102=t-102+1 by omega,run]
  simp [show t≠101 by omega]

private theorem localStep (x : Row) (j : Int) (l : t<span (f n)) :
    course x f 0 (date f n+t+1) j≠step (course x f 0 (date f n+t)) j ↔
      t=101 ∧ f n=true ∧ j= -43 := by
  rw [Nat.add_assoc,segment _ (by omega : t+1≤span (f n)),segment _ (Nat.le_of_lt l),delta]

theorem deviations (x : Row) (f : Faults) (t : Nat) (j : Int) :
    course x f 0 (t+1) j≠step (course x f 0 t) j ↔
      ∃n,t+1=date f n+102 ∧ f n=true ∧ j= -43 := by
  constructor
  · obtain ⟨n,a,b⟩ := cover f t
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le a
    rw [date] at b
    rw [localStep x j (by omega : u<span (f n))]
    rintro ⟨rfl,e,h⟩
    exact ⟨n,rfl,e,h⟩
  rintro ⟨n,a,b,l⟩
  rw [show t=date f n+101 by omega,localStep x j (by have := length (f n);omega : 101<span (f n))]
  exact ⟨rfl,b,l⟩

theorem transmitted (g : Live x busy i high true) (f : Faults) (n : Nat) :
    let z := course x f 0
    early (z (date f n+75))=flag ∧ send (step (z (date f n+101)))=flag ∧
    send (z (date f n+102))=(if f n then remnant else flag) ∧
    get (z (date f n+12205))=(if f n then ordinary true else flag) := by
  dsimp only
  have d := (every g f n).ready
  have b := length (f n)
  have a := erased d
  have c := lost d
  rw [segment x (by omega : 75≤span (f n)),segment x (by omega : 101≤span (f n)),
    segment x (by omega : 102≤span (f n)),segment x (by omega : 12205≤span (f n))]
  cases f n
  · exact ⟨prior d,a.1,a.1,c.1⟩
  · simp only [attempt,if_true,trial,if_pos (by decide : 75<102),if_pos (by decide : 101<102),
      if_neg (by decide : ¬102<102),if_neg (by decide : ¬12205<102),Nat.sub_self]
    exact ⟨prior d,a.1,a.2,c.2⟩

theorem test (g : Live x busy i high true) (f : Faults) (n : Nat) :
    observed (course x f 0) (date f n+910) ↔ get (course x f 0 (date f n+12205))=flag := by
  rw [(reading (n:=n) (f:=f) (t:=910) g (by have := length (f n);omega)).1,
    (transmitted g f n).2.2.2]
  cases f n <;> decide

end Rule30.DoubleRelay.Reel.Station.Siren
