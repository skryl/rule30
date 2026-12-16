import Rule30.DoubleRelayBobbinTrackHeddlePaceTagStop

/-! Rewriting just one initial instruction bit replaces its own generated packet and shifts every later one by exactly eleven ticks. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Heddle.Pace.Tag
open CTS (Config Program)
set_option Elab.async false
set_option maxHeartbeats 2500000

variable (v : Data) (j : Fin 3) (b : Bool)
def setBit : Data := fun i => if i=j then b else v i

theorem one (east : Row) :
    board east (setBit v j b)=Settle.put (board east v) (site j) b := by
  have inj : ∀i k : Fin 3,site i=site k → i=k := by decide
  funext k
  by_cases e : ∃i,k=site i
  · obtain ⟨i,rfl⟩ := e
    rw [Settle.put,read,read,setBit]
    by_cases d : i=j
    · simp [d]
    rw [if_neg d,if_neg (fun h => d (inj i j h))]
  rw [Settle.put,if_neg (fun h => e ⟨j,h⟩)]
  exact common _ _ _ _ fun i h => e ⟨i,h⟩

theorem fixed {i : Nat} (l : i≤j.val) :
    turn (setBit v j b) i=turn v i := by
  induction i with
  | zero => rfl
  | succ k ih =>
    have a : (⟨k%3,by omega⟩ : Fin 3)≠j := by
      intro e
      have f : k%3=j.val := congrArg Fin.val e
      omega
    rw [turn,turn,ih (by omega),setBit,if_neg a]

theorem lengthChange {i : Nat} (l : j.val<i) (a : i≤3) :
    turn (setBit v j false) i=turn (setBit v j true) i+1 := by
  induction i with
  | zero => omega
  | succ k ih =>
    by_cases d : k=j.val
    · subst k
      rw [next,next,fixed v j false (Nat.le_refl _),fixed v j true (Nat.le_refl _)]
      simp [setBit,gap,Nat.add_assoc]
    have z : (⟨k%3,by omega⟩ : Fin 3)≠j := by
      intro e
      have f : k%3=j.val := congrArg Fin.val e
      omega
    rw [turn,turn,ih (by omega) (by omega)]
    simp only [setBit,if_neg z]
    omega

theorem switched (east : Row) :
    let x := Settle.put (board east v) (site j) b
    let i := turn v j.val
    raw x i=b ∧ (signal x (date v j.val+22) ↔ b=true) := by
  intro x i
  have e := Pace.write east (setBit v j b) j
  have g := admitAt east (setBit v j b) j
  have u : setBit v j b j=b := if_pos rfl
  rw [one, date, fixed v j b (Nat.le_refl _),u] at e g
  refine ⟨?_,g⟩
  rwa [raw,atTick,show 23+11*i=11*turn v j.val+3+20 by unfold i;omega]

theorem shifted (k : Fin 3) (l : j<k) :
    let t := fun w => time (child w k)
    t (setBit v j false)=t (setBit v j true)+11 := by
  have e := lengthChange v j (i:=k.val) l (by omega)
  simp only [child,time,atTick]
  repeat' first | omega | split

end Rule30.DoubleRelay.Bobbin.Track.Heddle.Pace.Tag
