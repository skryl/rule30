import Rule30.ForwardLoomDialGap

/-! The detector is stationary. The single sample rate is fixed
for the entire length, including every diagnostic trajectory. -/
namespace Rule30.SparseTag.Ratio.Dial
open ForwardLoom
open Balance (Station)
open Scale (detector stop)
open Rotor.Front.Pair.Compass.Queue.Flare

variable (n e : Nat)

def release := run (start n e) (station n).ticks
def delayTime := stop (station n).tape (station n).threshold
def report := (station n).ticks+delayTime n+1224

theorem lowerSame (d : Nat) (i : Int) (h : i<(station n).point) :
    release n d i=release n e i := by
  rw [release,release,start,start,Station.start,Station.start,
    ((station n).restored _).1,((station n).restored _).1]
  exact Balance.below _ _ _ _ h

theorem margin (b : Bool) :
    Weave.score (station n).tape b=(station n).threshold+b.toNat := by
  have s : (station n).sense=true := Lens.sense n
  rw [(station n).value,s,Station.threshold]
  have a : Weave.score [some true] (b==true)=b.toNat := by cases b <;> decide
  have d : (station n).work=[some true] := rfl
  have e : (station n).limit=0 := rfl
  rw [d,e,a,Nat.zero_add]

theorem releaseAll (x : Row) (a : ∀i,i<(station n).point → x i=release n e i)
    (u : Nat) :
    detector.fires (run x u) ↔ u=delayTime n+1224 ∧ x (station n).point=true := by
  have q := Balance.keepBelow ((station n).installed (rate n*e)) a
  have z := q.late rfl (by rw [margin];omega) u
  rw [←Station.point,margin] at z
  rw [z,delayTime]
  cases x (station n).point <;> simp

theorem allTimesAt (t : Nat) :
    detector.fires (run (start n e) t) ↔ t=report n ∧ value n e=true := by
  let T := (station n).ticks
  by_cases f : t≤T
  · have a : ¬detector.fires (run (start n e) t) :=
      (station n).before ((station n).source (rate n*e)) f
    have g : T<report n := by unfold report T;omega
    simp [a,show t≠report n by omega]
  have g := releaseAll n e (release n e) (by intros;rfl) (t-T)
  rw [release,pin,←run_add,show (station n).ticks+(t-T)=t from Nat.add_sub_of_le
    (by omega : T≤t)] at g
  rw [g,report]
  unfold T at f
  cases value n e <;> simp <;> omega

theorem fixed (x : Row) :
    start n e=Quick.Seven.Library.Steer.Back.repair ((station n).source (rate n*e))
      (station n).ticks ((station n).point-1)
      (Balance.board x (station n).tape (station n).threshold) := by
  refine (station n).dummy ((station n).source (rate n*e)) x ?_
  have g := Focus.Path.earlier (loaded n (entry n)) (show
    (clock n (entry n)).E=Rotor.Front.Pair.Compass.Queue.launch 0 (raw n true) from rfl)
    (path n).live (show 0<index n by unfold index;omega)
  rw [duration,←period n (entry n),ageEq]
  exact Nat.mul_pos (clock n (entry n)).positive (Nat.lt_of_le_of_lt (Nat.zero_le _) g)

end Rule30.SparseTag.Ratio.Dial
