import Rule30.QueueDialSparkSquare

/-! A deterministic choice among just three local masks. The later clock has the same requested tap or the next site to its east. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Spark
open Pulse (Word)
open Fast (Clock raw shape)
open Ruler (frame)
open Flare.Focus.Path (live)
open Binary (age parse Move elapsed)
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track (machine thin)
open DoubleRelay.Bobbin.Track.Timing (ten warning)
open QueueVeto.FuseTrack (Trial Ready)
open TrackSignal (atRank)
local notation "program" => TrackSignal.table
local notation "tapeAt" => HiddenTile.Ivy.Fifo.line
local notation "input" => Weave.input
set_option maxRecDepth 4200
set_option maxHeartbeats 180000
open Portal (Test)
local notation "vote" => ForwardLoom.Bobbin.Dispatch.parity
local notation "FT" => QueueVeto.FuseTrack.Trial

open Tower.Sentry.Canal hiding start
open Solo.Gate (port entry)
open Ruler.Logic (delta step_delta)
open Flare.Copy (flip)
open Flare.Focus (aged location)
set_option Elab.async false

structure Choice where
  row : Row
  pin : Int
  lead : Int

def pick (x : Row) (i : Int) (t : Nat) : Choice :=
  if frame (far x i) t (i+1) then ⟨far x i,i+1,i+2⟩
  else if frame (near x i) t i then ⟨near x i,i,i+1⟩
  else if frame (far x i) t i then ⟨far x i,i,i+2⟩
  else ⟨near (far x i) i,i,i+2⟩

structure Works (y : Choice) (x : Row) (i : Int) (t : Nat) : Prop where
  left : i≤y.pin
  right : y.lead≤i+2
  gap : y.pin<y.lead
  west : ∀k≤i,y.row k=x k
  east : ∀k>y.lead,y.row k=x k
  on : y.row y.lead=true
  off : y.row y.pin=false
  sync : Rightmost (frame y.row t) y.row y.pin

theorem result {x : Row} {i : Int} {t : Nat} (h : Rightmost (frame x t) x i)
    (e : t%2=0) (f : ∀j≤i+2,x j=false) : Works (pick x i t) x i t := by
  have r : ∀j≥i+2,frame (far x i) t j=far x i j :=
    stable (fun j l => h.2 _ (by omega))
  have n : ∀j≥i+1,frame (near x i) t j=near x i j :=
    stable (fun j l => h.2 _ (by omega))
  have z : far x i (i+1)=false := by rw [far,Flare.Copy.flip,if_neg (by omega),f _ (by omega)]
  have a : near x i i=false := by rw [near,Flare.Copy.flip,if_neg (by omega),f _ (by omega)]
  have b : far x i i=false := by rw [far,Flare.Copy.flip,if_neg (by omega),f _ (by omega)]
  have c : near (far x i) i i=false := by rw [near,Flare.Copy.flip,if_neg (by omega),b]
  have u : far x i (i+2)=true := by rw [far,Flare.Copy.flip,if_pos rfl,f _ (by omega)];rfl
  have v : near x i (i+1)=true := by rw [near,Flare.Copy.flip,if_pos rfl,f _ (by omega)];rfl
  have w : near (far x i) i (i+2)=true := by rw [near,Flare.Copy.flip,if_neg (by omega),u]
  unfold pick
  split
  · rename_i m
    exact ⟨by simp <;> omega,Int.le_refl _,by simp <;> omega,fun j l => by
      change far x i j=_;rw [far,Flare.Copy.flip,if_neg (by omega)],
      fun j l => ((changed x (i+2)).2 j l).symm,u,z,
      by change Rightmost _ _ (i+1);exact ⟨by change frame (far x i) t (i+1)≠far x i (i+1);rw [m,z];decide,fun j l => r j (by omega)⟩⟩
  rename_i m
  have r' : ∀j≥i+1,frame (far x i) t j=far x i j := by
    intro j l
    by_cases k : j=i+1
    · rw [k,z];exact Bool.eq_false_iff.mpr m
    exact r j (by omega)
  split
  · rename_i p
    refine ⟨Int.le_refl _,by simp <;> omega,by simp <;> omega,?_,fun j l => ((changed x (i+1)).2 j l).symm,v,a,?_⟩
    · intro j l;change near x i j=_;rw [near,Flare.Copy.flip,if_neg (by omega)]
    exact ⟨by change frame (near x i) t i≠near x i i;rw [p,a];decide,fun j l => n j (by change i<j at l;omega)⟩
  rename_i p
  split
  · rename_i d
    refine ⟨Int.le_refl _,Int.le_refl _,by simp <;> omega,?_,fun j l => ((changed x (i+2)).2 j l).symm,u,b,?_⟩
    · intro j l;change far x i j=_;rw [far,Flare.Copy.flip,if_neg (by omega)]
    exact ⟨by change frame (far x i) t i≠far x i i;rw [d,b];decide,fun j l => r' j (by change i<j at l;omega)⟩
  rename_i d
  have y := stable r'
  have g := square x i e
  rw [Bool.eq_not_of_ne h.1,f _ (by omega),Bool.eq_false_iff.mpr p,Bool.eq_false_iff.mpr d] at g
  refine ⟨Int.le_refl _,Int.le_refl _,by simp <;> omega,?_,?_,w,c,?_⟩
  · intro j l
    change near (far x i) i j=_
    rw [near,Flare.Copy.flip,if_neg (by omega),far,Flare.Copy.flip,if_neg (by omega)]
  · intro j l
    change i+2<j at l
    exact ((changed (far x i) (i+1)).2 j (by omega)).symm.trans ((changed x (i+2)).2 j l).symm
  refine ⟨?_,fun j l => y j (show i+1≤j by change i<j at l;omega)⟩
  change frame (near (far x i) i) t i≠near (far x i) i i
  rw [c];simp at g;rw [g];decide

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Spark
