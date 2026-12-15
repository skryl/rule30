import Rule30.QuickStopQueueTrials
import Rule30.CompassQueueFlareRunwayError

/-! At each of the three vetoes, the moving parser also loses
all marked parses at the successful command time. The two-bit
input 11 has only an initial-bit veto and a provably ineffective
late edit. -/
namespace Rule30.Quick.Stop.Free.Port.Queue
open Rotor.Front.Pair.Compass.Queue
open Flare.Retry.Anchor.Runway (Tape onlyAddress)
open Flare.Retry.Anchor.Duet (Site)
open Ruler (frame)

def attempt (s : Tape) (d j t : Nat) :=
  fun i : Int => Flare.Retry.Anchor.Duet.edit (start s) d (1+↑j) t (i+↑t)

def Reject (s : Tape) (t d j : Nat) :=
  ¬(clock s).Mark 3 1 (attempt s d j t) ∧ Denied (start s) d j

private theorem present {s : Tape} {n k d j : Nat}
    (p : Site (clock s) n k d (1+↑j)) (h : Denied (start s) d j) :
    Reject s d d j := by
  refine ⟨?_,h⟩
  rintro ⟨l,w,_,g⟩
  have e : attempt s d j d=
      fun i => Flare.Copy.flip (run (start s) d) (1+↑j) (i+↑d) := by
    funext i
    rw [attempt,Flare.Retry.Anchor.Duet.edit,if_neg (by omega),Nat.sub_self,run]
  rw [e] at g
  exact p.2.2.2 l w g

theorem writer_reject : Reject child 98 0 85 := by
  refine ⟨?_,writer_denied⟩
  rintro ⟨l,w,v,c⟩
  have g : Rightmost (Flare.Copy.flip (start child) 86) (start child) 86 := by
    constructor
    · rw [Flare.Copy.flip,if_pos rfl];simp
    intro i h
    rw [Flare.Copy.flip,if_neg (by omega)]
  have q := g.after 98
  have e : attempt child 0 85 98=frame (Flare.Copy.flip (start child) 86) 98 := rfl
  have r : Rightmost (attempt child 0 85 98)
      ((clock child).row 49) ((clock child).tap 1) := by
    rw [first_site,e]
    exact ⟨q.1,fun j h => q.2 _ (by omega)⟩
  have a : (clock child).E+49=Rotor.Front.Pair.Compass.Queue.launch 3 [true] := rfl
  have y := onlyAddress c r a (by decide)
  rw [y] at v
  contradiction

theorem single_reject : Reject child 98 0 85 ∧ Reject child 98 98 175 :=
  ⟨writer_reject,present generated.2.1 child_denied⟩

theorem direct_reject : Reject direct 6 6 80 :=
  present originals.1 direct_denied

theorem early_change : Stable (Flare.Copy.flip (start long) 78) := by
  rw [alternate]
  exact negative _ rfl

theorem late_survives :
    alarm.fires (Flare.Retry.Anchor.Duet.edit (start long) 770 848 901) := by
  have h := (exact long 901).mpr ⟨rfl,rfl⟩
  intro j
  have l : alarm.start+↑j.val≤4 := by
    have b := j.isLt
    change j.val<5 at b
    change (0:Int)+↑j.val≤4
    omega
  rw [long_unchanged _ (by decide) _ l]
  exact h j

end Rule30.Quick.Stop.Free.Port.Queue
