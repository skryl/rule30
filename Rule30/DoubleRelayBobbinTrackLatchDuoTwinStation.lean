import Rule30.DoubleRelayBobbinTrackLatchDuoTwinAlarm

/-! Installation on a common western period through site 12.
Forcing the tick-two NAND high cannot interrupt the later test. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Duo.Twin
open Rotor.Front.Pair.Compass.Queue.Flare
open Center (word_bit)
open Center.Reverse (short)
open Center.Reverse renaming word → wrd
set_option Elab.async false
open Shutter (Verdict)

def Aligned (t : Nat) (A : Int) := 32*↑t+153≤A ∧ (38+A+39*↑t)%143=122

variable {x : Row} {A : Int} {a b c d : Bool} {t : Nat}

theorem Aligned.exterior (f : Aligned t A) (g : Loaded (run x t) A a b c d)
    {s : Nat} (e : s≤t) : Base (run x s) 13 (51+39*↑s) := by
  have r : Base (run (run x s) (t-s)) A 122 := by
    rw [←run_add,Nat.add_sub_of_le e]
    exact g.1
  intro j l
  rw [Back.past r j (by unfold Aligned at f;omega)]
  exact same (by unfold Aligned at f;omega)

theorem Aligned.armed (f : Aligned t A) (g : Loaded (run x t) A a b c d) :
    Armed x (site 0) := by
  have y : Base x 13 51 := f.exterior g (Nat.zero_le _)
  rw [show site 0=9 by decide]
  refine ⟨fun j l=>?_,?_⟩
  · rw [y j (by omega),show 47+(j-9)=51+(j-13) by omega]
  rw [wrd,wrd,wrd,wrd,wrd,y _ (by decide),y _ (by decide),y _ (by decide),y _ (by decide)]
  decide

theorem verdict (f : Aligned t A) (g : Loaded (run x t) A a b c d) :
    Verdict x (date t A (a && b)) ((a && b) || (c && d)) := by
  have l : 153≤A := by unfold Aligned at f;omega
  have q : (122-A)%13=12 := by unfold Aligned at f;omega
  have w : Beam.waiting x (t+2) := by
    intro j e
    rcases Nat.lt_or_ge j t with z|z
    · exact (f.exterior g (Nat.le_of_lt z)).quiet (by decide) (by omega)
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le z
    rw [run_add]
    exact (Frame.advance g u).1.quiet (by omega) (by omega)
  have h := g.judge (i:=false) l q (f.armed g) w (run_add ..)
  simp only [output,early,Bool.not_false,Bool.and_true] at h
  rw [show date t A (a && b)=remaining (t+2) A (a && b) by
    unfold date remaining;split <;> omega]
  exact h

theorem inhibited (f : Aligned t A) (g : Loaded x A a b c d) :
    Verdict (trial x A true) (2*A.toNat+34) (c && d) := by
  let m := (8*(t+2))%11
  have k : site m+3<A-2 := by unfold site m;unfold Aligned at f;omega
  have v (j : Int) (l : j<A-2) : trial x A true j=bit (47+(j-site m)) := by
    rw [(g.level true).1 j l]
    exact same (by unfold site m;unfold Aligned at f;omega)
  have h : Armed (trial x A true) (site m) := by
    refine ⟨fun j l=>v j (by omega),?_⟩
    rw [wrd,wrd,wrd,wrd,wrd,v _ (by omega),v _ (by omega),v _ (by omega),v _ (by omega),
      show site m-site m=0 by omega,show site m+1-site m=1 by omega,
      show site m+1+1-site m=2 by omega,show site m+1+1+1-site m=3 by omega]
    decide
  have l : 153≤A := by unfold Aligned at f;omega
  have q : (122-A)%13=12 := by unfold Aligned at f;omega
  have e := g.judge (i:=true) (t:=0) l q h (fun _ r=>by omega) rfl
  simpa only [remaining,output,early,Bool.not_true,Bool.and_false,Bool.false_or,
    Bool.false_eq_true,if_false,Nat.zero_add] using e

theorem intervention (f : Aligned t A) (g : Loaded (run x t) A a b c d)
    (p : (a && b)=true) :
    trial (run x t) A true=Quiet.Beam.veto x (t+2) (A+8) ∧
    Verdict x (t+2*A.toNat+14) true ∧
    Verdict (Quiet.Beam.veto x (t+2) (A+8)) (2*A.toNat+34) (c && d) := by
  have h : trial (run x t) A true=Quiet.Beam.veto x (t+2) (A+8) := by
    funext j
    rw [trial,if_pos rfl,Frame.block,Quiet.Beam.veto,run_add]
    by_cases q : j=A+8
    · rw [if_pos q,if_pos q,q,g.nand,p];rfl
    rw [if_neg q,if_neg q]
  refine ⟨h,?_,by rw [←h];exact inhibited f g⟩
  simpa only [p,date,if_pos rfl,Bool.true_or] using verdict f g

end Rule30.DoubleRelay.Bobbin.Track.Latch.Duo.Twin
