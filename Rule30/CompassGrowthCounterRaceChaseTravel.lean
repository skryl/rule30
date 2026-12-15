import Rule30.CompassGrowthCounterRaceChase

/-!
Exact trajectories for the finite local rules. One walker
travels east five sites per sixteen ticks. After the collision
the two travel west five sites per six ticks.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division.Store.Sum.Chase

def scout (t : Nat) : Point := ⟨ceil16 t,.outward ⟨t%16,by omega⟩⟩
def courier (t : Nat) : Point := ⟨t,.pursuing⟩
def back (x t : Nat) : Point := ⟨x-floor6 t,.home ⟨t%6,by omega⟩⟩

private theorem shift16 (t k : Nat) : ceil16 (t%16+k)+5*(t/16)=ceil16 (t+k) := by
  unfold ceil16
  rw [show 5*(t+k)+15=5*(t%16+k)+15+16*(5*(t/16)) by omega,Nat.add_mul_div_left _ _ (by decide)]

private theorem shift6 (t k : Nat) : floor6 (t%6+k)+5*(t/6)=floor6 (t+k) := by
  unfold floor6
  rw [show 5*(t+k)=5*(t%6+k)+6*(5*(t/6)) by omega,Nat.add_mul_div_left _ _ (by decide)]

theorem east (t : Nat) : walk (scout t)=scout (t+1) := by
  dsimp [scout,walk,gait]
  simp only [show (t%16+1)%16=(t+1)%16 by omega]
  have a := shift16 t 0
  have b := shift16 t 1
  by_cases h : ceil16 (t%16+1)>ceil16 (t%16)
  · rw [if_pos h];dsimp;congr 1;unfold ceil16 at *;omega
  rw [if_neg h];dsimp;congr 1;unfold ceil16 at *;omega

theorem west (x t : Nat) : walk (back x t)=back x (t+1) := by
  dsimp [back,walk,gait]
  simp only [show (t%6+1)%6=(t+1)%6 by omega]
  have a := shift6 t 0
  have b := shift6 t 1
  by_cases h : floor6 (t%6+1)>floor6 (t%6)
  · rw [if_pos h];dsimp;congr 1;unfold floor6 at *;omega
  rw [if_neg h];dsimp;congr 1;unfold floor6 at *;omega

def outbound (t : Nat) : Pair :=
  ⟨if t<153 then ⟨0,.waiting ⟨153-t,by omega⟩⟩ else scout (t-153),dock.courier⟩

theorem away (t : Nat) : next (outbound t)=outbound (t+1) := by
  have g : (outbound t).courier.mode≠.pursuing := by change Mode.idle≠.pursuing;decide
  rw [next]
  simp only [g,and_false,if_false]
  by_cases b : t<153
  · rw [outbound,outbound,if_pos b]
    by_cases v : t+1<153
    · rw [if_pos v]
      dsimp [walk,gait]
      rw [if_neg (by omega)]
      simp only [show 153-t-1=153-(t+1) by omega]
      rfl
    rw [show t=152 by omega];rfl
  rw [outbound,outbound,if_neg b,if_neg (by omega)]
  dsimp only
  rw [east,show t-153+1=t+1-153 by omega]
  rfl

theorem timed (d : Nat) : runWalk (arm dock) d=outbound d := by
  induction d with
  | zero => rfl
  | succ d ih => rw [runWalk,ih,away]

theorem ignored (d : Nat) : arm (outbound d)=outbound d := by
  have h : (outbound d).scout.mode≠.idle := by
    unfold outbound;split <;> intro h <;> cases h
  rw [arm,if_neg (by simp [h])]

theorem more (d e : Nat) : runWalk (outbound d) e=outbound (d+e) := by
  rw [←timed,←add,timed]

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division.Store.Sum.Chase
