import Rule30.CopperGuardLockResult

/-!
Both outcomes of the diagnostic experiment. On the unedited orbit
the station accepts. On a copy one cell changed strictly during
the selected phase-two write vetoes the verdict forever and erases
all later scheduled parses. The timing does not activate the observer.
-/
namespace Rule30.Copper.GuardLock
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Queue.Fast (Clock raw)
open Queue.Binary (age body)
open Queue.Flare (Base gate terminal Socket same inspect)
open Queue.Flare.Mill (slide slideRun)
open CTS (Program)
open Ruler (frame)
set_option maxRecDepth 8192
set_option Elab.async false
open Queue.Flare.Focus.Path (state live)
open Queue.Binary (elapsed Loaded Move parse)
open Queue.Flare.Focus (train)
open DoubleRelay.Bobbin
open GuardChime
open GuardPrompt (ray basis)
open GuardPier (Alarm FirstAlarm alert strip span pin place rank endAt post)

open Track.Fixed (source)
open GuardBoundary (position turn)
variable (x y : Nat)

def wire (s : Nat) := opportunity source (tape x y) (position x y) (index x y) s
def edited (s : Nat) := trial (row x y) (offset x y+s) (wire x y s)
def blocked (s : Nat) := ∀k,index x y<k → active x y k → ∀ v,
    ¬parse (reader x y) (raw source).length (image x y k (edited x y s)) k v=true

theorem genuine (h : y<x) :
    (tape x y).length<index x y ∧
    (queue x y (index x y)).phase.val=2 ∧ Write source (tape x y) (index x y) := by
  obtain ⟨l,a,b,_⟩ := GuardBoundary.generatedHead x y h
  obtain ⟨v,u,e⟩ := GuardBoundary.chosen x y h
  exact ⟨l,b,a,v,Weave.letter false,by decide,u,e⟩

theorem insideWrite (h : y<x) :
    ∃ t s, atTime x y (index x y)<s ∧ s<atTime x y (index x y+1) ∧
      dateAt x y (turn x y)+span source≤t ∧ wire x y s+↑t=↑(offset x y+s) ∧
      Verdict source (actual (row x y)) t=some true ∧
      Verdict source (edited x y s) (t+1)=some false ∧
      ¬Fires source (edited x y s) ∧ blocked x y s := by
  obtain ⟨k,m,e⟩ := GuardBoundary.openPort x y h
  obtain ⟨l,d,f,r⟩ := GuardBoundary.afterGeneration x y h
  have w := (genuine x y h).2.2
  have v : atTime x y (index x y+1)≤atTime x y (turn x y) := by
    rcases Nat.lt_or_eq_of_le (show index x y+1≤turn x y from l) with a|a
    · exact Nat.le_of_lt (strictly source _ (GuardBoundary.presentNext x y) a)
    rw [a];exact Nat.le_refl _
  have a : distance source (age 0 (tape x y))≤post source (index x y) k :=
    Nat.le_trans (Nat.le_add_right _ _) (GuardBoundary.roomNext x y m)
  have b : 170≤rank (index x y) := by
    have z := GuardBoundary.fromReference y
    unfold index rank GuardBoundary.command
    omega
  have q : tick source (tape x y) (index x y+1)+span source≤
      tick source (tape x y) (index x y)+d :=
    Nat.le_trans (Nat.add_le_add_right v _) r
  obtain ⟨s,_,_,u,z,g,c,n⟩ := GuardLock.gate f e a (GuardBoundary.room _ _) b w q
  have t := lightSide f e (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_left (Nat.lt_of_le_of_lt (Nat.zero_le _) z)) q)
  refine ⟨due source (tape x y) (index x y) d,s,u,z,?_,?_,?_,?_,?_,?_⟩
  · rw [dateAt,Nat.add_assoc]
    exact Nat.add_le_add_left r _
  · have move : ∀ (w : Int) (t s a : Nat),w+↑t=↑s → w+↑(a+t)=↑(a+s) := by
      intros;omega
    exact move _ _ _ _ g
  · rw [installed];exact t.1
  · rw [edited,installed];exact c
  · rw [edited,installed];exact n
  intro j hj o v
  rw [image,edited,installed]
  exact loss _ z hj o v

end Rule30.Copper.GuardLock
