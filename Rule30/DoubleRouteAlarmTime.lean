import Rule30.DoubleRouteAlarmGap
import Rule30.DoubleRouteAlarmEarly

/-!
The controlled wait can be arbitrarily long. Identify all the dark
ticks from the exact signed zero schedule, and the high interval
immediately before the last report.
-/
namespace Rule30.Double.Route.Toffoli.Alarm
open Mask

def firstTick (i j : Nat) := 2048*min i j
def lastTick (i j : Nat) := 2048*max i j

variable (w d : Bool) (i j : Nat)

theorem last_date :
    last (mask w d) (source i j)=32*max (i:Int) j := by
  have nz (t : Int) : (atTime (mask w d) (source i j) t).tag≠0 ↔
      t=32*i ∨ t=32*j := by
    simp only [ne_eq,State.tag_eq_zero,source,((ready w d).dates i j t).1,
      ((ready w d).dates i j t).2]
    omega
  have h := (nz _).mp (last_active (mask w d) (source i j))
  have a := bounds ((nz (32*i)).mpr (Or.inl rfl))
  have b := bounds ((nz (32*j)).mpr (Or.inr rfl))
  omega

theorem length : span (mask w d) (source i j)=32*(max i j-min i j) := by
  have a := span_eq (mask w d) (source i j)
  rw [last_date,source,(ready w d).first_date] at a
  unfold source
  omega

theorem before_first (t : Nat) (l : t≤firstTick i j) :
    ¬detector.fires (run (row w d i j) t) := by
  have e : ∃ v, Rotor.Front.Pair.Compass.Switch.Strip (run (row w d i j) t) 0 v := by
    rw [row,install,Compiler.install,world.after]
    exact world.strip ..
  obtain ⟨v,h⟩ := e
  apply early (k:=firstTick i j-t) (w:=w) (d:=d) (tag_active i j) h
  rw [← run_add,Nat.add_sub_of_le l,firstTick,arrives]
  exact strip w d i j

private theorem level {t : Nat} (u : firstTick i j≤t) (l : t≤lastTick i j) :
    run (row w d i j) t 0=
      Pulse.sample (span (mask w d) (source i j)) (tags (mask w d) (source i j))
        (lastTick i j-t) := by
  rw [row,install,Compiler.install,world.after,
    show 64* -last (mask w d) (source i j)+↑t= -↑(lastTick i j-t:Nat) by
      rw [last_date];unfold lastTick at *;omega]
  apply Stored.sample
  rw [Stored.distance,length]
  unfold firstTick at u
  unfold lastTick
  omega

theorem gap_low {k : Nat} (a : 0<k) (b : firstTick i j+k+56≤lastTick i j) :
    run (report w d i j) k 0=false := by
  rw [← arrives,← run_add]
  change run (row w d i j) (firstTick i j+k) 0=false
  rw [level _ _ _ _ (by omega) (by omega),Pulse.sample]
  split
  · by_cases h : 56≤(lastTick i j-(firstTick i j+k))%64
    · exact Pulse.slot_dark _ h
    apply Pulse.slot_empty
    have time := last_date w d i j
    unfold source at time
    simp only [tags,source,time,State.tag,((ready w d).dates i j _).1,
      ((ready w d).dates i j _).2]
    unfold firstTick lastTick at *
    repeat' split
    all_goals omega
  rfl

theorem high {t : Nat} (l : firstTick i j≤t)
    (a : t+11≤lastTick i j) (b : lastTick i j≤t+55) :
    run (row w d i j) t 0=true := by
  have p : (tags (mask w d) (source i j) 0).val≠0 := by
    simpa only [tags,Int.natCast_zero,Int.sub_zero] using last_active (mask w d) (source i j)
  rw [level _ _ _ _ l (by omega),Pulse.sample,
    show (lastTick i j-t)/64=0 by omega,if_pos (Nat.zero_le _),
    Nat.mod_eq_of_lt (show lastTick i j-t<64 by omega),Pulse.slot,if_neg (by omega),
    decide_eq_true (by omega)]

theorem late (t : Nat) (l : lastTick i j≤t+55) :
    ¬detector.fires (run (row w d i j) t) := by
  by_cases after : lastTick i j≤t
  · obtain ⟨k,rfl⟩ : ∃ k, t=lastTick i j+k := ⟨t-lastTick i j,by omega⟩
    rw [run_add,row,install,Compiler.install,world.after,
      show 64* -last (mask w d) (source i j)+↑(lastTick i j)=0 by
        rw [last_date];unfold lastTick;omega,world.zero]
    exact silent ((stored (mask w d)).terminal_marked _ _) k
  by_cases pre : t≤firstTick i j
  · exact before_first w d i j t pre
  intro hit
  let k := min t (lastTick i j-11)
  have e : run (row w d i j) k 0=true := by
    apply high
    all_goals unfold k;unfold firstTick lastTick at *;omega
  rw [dark hit k (by unfold k;omega) (by unfold k;omega)] at e
  contradiction

theorem nonjoint (h : i≠j) : tag i j=1 ∨ tag i j=2 := by
  unfold tag
  split
  · exact Or.inl rfl
  split
  · exact Or.inr rfl
  omega

end Rule30.Double.Route.Toffoli.Alarm
