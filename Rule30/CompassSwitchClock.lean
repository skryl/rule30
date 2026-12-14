import Rule30.CompassSwitchProgram

/-!
A finite clock prefix with one shortened interval at each of the
two zero visits. It ends in the ordinary period-155 rail and the
ten-tick stationary processor.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Switch
open Quick.Decade (packed Schedule Accepts Matches)
open Plan.Packed (join join_right)

def clock (t : Nat) :=
  decide (t≠9 ∧ (t<17 ∨ 137<t ∨ t%10≠7) ∧ (t<145 ∨ t%10≠5))

def schedule : Schedule := fun t => (clock t,false)

def initial (u : Bool) := join 1 7 (if u then 32 else 48) program

def seed (u : Bool) := Quick.Decade.start (Quick.Decade.ground 0) schedule 146 (initial u)
def finalWord (u : Bool) := Quick.Decade.word (initial u) schedule 146

theorem seed.armed (u : Bool) : Armed (seed u) := by
  intro i
  rw [seed,Quick.Decade.start,show (8:Int)+↑i=1+↑(i+7:Nat) by omega,
    Quick.Decade.east,initial]
  simpa [Plan.Packed.bit] using join_right (L:=1) (j:=0) (n:=7) (i:=i+7)
    (x:=if u then 32 else 48) (y:=program) (by omega)

theorem seed.raw (u : Bool) : Switch.raw (seed u)=⟨false,true,!u,false⟩ := by
  cases u <;> rfl

theorem seed.mode (u : Bool) (j : Int) (h : j≠5) : seed (!u) j=seed u j := by
  by_cases l : j≤0
  · simp [seed,Quick.Decade.start,packed,l]
  by_cases hi : 8≤j
  · obtain ⟨k,rfl⟩ : ∃ k : Nat, j=8+↑k := ⟨(j-8).toNat,by omega⟩
    exact (armed _ _).trans (armed _ _).symm
  obtain ⟨i,rfl⟩ : ∃ i : Nat, j=1+↑i := ⟨(j-1).toNat,by omega⟩
  rw [seed,seed,Quick.Decade.start,Quick.Decade.start,Quick.Decade.east,Quick.Decade.east]
  exact (show ∀ b : Bool, ∀ k : Fin 7, k.val≠4 →
    (initial (!b)).testBit k.val=(initial b).testBit k.val by decide) u ⟨i,by omega⟩ (show i≠4 by omega)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 5000 in
theorem accepted (u : Bool) : Accepts (initial u) schedule 146 := by
  have a : ∀ b : Bool, ∀ i : Fin 146,
      Matches (schedule i.val) (Quick.Decade.word (initial b) schedule i.val) := by
    unfold Matches
    decide +kernel
  exact fun i hi => a u ⟨i,hi⟩

set_option maxRecDepth 5000 in
theorem ready (u : Bool) : Quick.Ready (finalWord u) := by
  cases u <;> unfold Quick.Ready <;> decide +kernel

theorem enters (u : Bool) : run (seed u) 146=Quick.Decade.row (finalWord u) :=
  (accepted u).final _

theorem later (t : Nat) : clock (146+t)=decide (t%10≠9) := by
  unfold clock
  by_cases h : t%10=9
  · rw [decide_eq_false (show ¬t%10≠9 by omega),decide_eq_false (by omega)]
  rw [decide_eq_true h,decide_eq_true (by omega)]

theorem timing (u : Bool) (t : Nat) : run (seed u) t 0=clock t := by
  by_cases h : t<146
  · exact (accepted u).pin _ _ h
  obtain ⟨k,rfl⟩ : ∃ k, t=146+k := ⟨t-146,by omega⟩
  rw [run_add,enters,Quick.Decade.timing (ready u),later]

theorem low (u : Bool) (t : Nat) (h : run (seed u) t 0=false) :
    run (seed u) t 1=false := by
  by_cases ht : t<146
  · rw [timing] at h
    have m := accepted u t ht
    simp only [Matches,schedule,h,Bool.false_or] at m
    rw [seed,(accepted u).run _ _ (by omega),show (1:Int)=1+↑(0:Nat) by decide,
      Quick.Decade.east]
    exact m
  obtain ⟨k,rfl⟩ : ∃ k, t=146+k := ⟨t-146,by omega⟩
  rw [run_add,enters] at h ⊢
  exact Quick.Decade.low (ready u) k h

end Rule30.Rotor.Front.Pair.Compass.Switch
