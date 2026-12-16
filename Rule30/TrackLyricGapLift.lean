import Rule30.TrackLyricGapScope
import Rule30.TrackLyricScramble
import Rule30.TrackLyricHorizon

/-! On an unbounded family, a letter discarded by the first halving
sweep controls whether the later pulse gap occurs. The halting and
running rows have exactly equal pulse decisions at all times for
each setting of that letter. This equality needs no simulation. -/
namespace Rule30.TrackLyric.Gap
open HiddenTile.Ivy.Fifo (Word line)
open DoubleRelay.Bobbin
open Burst (trip)
open Lift (marked supplied)
open scoped List
set_option Elab.async false
set_option maxHeartbeats 850000
set_option maxRecDepth 850

def launch (u : Word) := install.row (Sender.patch u [])
def shortTape (d : Bool) := Weave.input (false::d::List.replicate 37998 false)
def sample (d : Bool) := launch (shortTape d)
def lifted (h : Nat) (b d : Bool) := launch (supplied h b d)

theorem extendsTape (h : Nat) (l : 14≤h) (b d : Bool) :
    shortTape d <+: supplied h b d := by
  apply Sender.mapPrefix
  have q : 32768≤2^(h+1) := Nat.pow_le_pow_right (by decide : 0<2) (show 15≤h+1 by omega)
  rw [Lift.pattern]
  refine ⟨List.replicate (2*2^(h+1)-2-37998) false++Lift.grow (h+1) [b,false,false],?_⟩
  rw [List.cons_append,List.cons_append,←List.append_assoc,List.replicate_append_replicate,
    show 37998+(2*2^(h+1)-2-37998)=2*2^(h+1)-2 by omega]

theorem enough (d : Bool) : 593569<12+2*(shortTape d).length := by
  rw [shortTape,Weave.length,List.length_cons,List.length_cons,List.length_replicate]
  decide

theorem samePrefix {u v : Word} (l : u <+: v) (j : Int) (e : j<12+2*(u.length:Int)) :
    launch u j=launch v j := by
  by_cases f : j<8
  · rw [launch,launch,built,built,
      Penta.Toll.East.StrikeGrid.Controller.row,Penta.Toll.East.StrikeGrid.Controller.row,
      if_pos f,if_pos f]
  exact Sender.agreeEast (a:=[]) (b:=[]) l (east _) (east _) j (by omega) e

theorem samePickup (h : Nat) (l : 14≤h) (b d : Bool) :
    trip (lifted h b d)=trip (sample d) := by
  have q := enough d
  have a := extendsTape h l b d
  have first : run (sample d) 593396 168=run (lifted h b d) 593396 168 :=
    light_cone (fun j _ _ => samePrefix a j (by omega))
  have last : run (sample d) 593404 165=run (lifted h b d) 593404 165 :=
    light_cone (fun j _ _ => samePrefix a j (by omega))
  rw [trip,trip,first,last]

/-- The positive and negative pulse histories agree even without
knowing which of the two possible schedules actually occurs. -/
theorem both (h : Nat) (l : 14≤h) (d : Bool) :
    (∀k,12≤(line Lift.program (supplied h true d) k).length) ∧
    (∀i,(line Lift.program (supplied h false d) (200*2^(h+1)+40*i)).length=8) ∧
    train (lifted h true d)=train (lifted h false d) :=
  ⟨Lift.running h d,Lift.recurring h d,traceEq (u:=Sender.patch (supplied h true d) [])
    (v:=Sender.patch (supplied h false d) [])
    ((samePickup h l true d).trans (samePickup h l false d).symm)⟩

/-- Only these two local observations are needed to label the two
common schedules. They are checked by the --common replay. -/
def Seen := ∀d,trip (sample d)=(!d)

theorem labels (s : Seen) (h : Nat) (l : 14≤h) (b d : Bool) (t : Nat) :
    beat (lifted h b d) t ↔ ∃k,t=524288*k+70515 ∧ (k=0 ∨ d=false) := by
  have a : trip (lifted h b d)=true ↔ d=false := by
    rw [samePickup h l,s]
    simp
  refine (output (Sender.patch (supplied h b d) []) t).trans ?_
  apply exists_congr
  exact fun _ => and_congr Iff.rfl (or_congr Iff.rfl a)

theorem detected (s : Seen) (h : Nat) (l : 14≤h) (b d : Bool) (cut : Nat) :
    (∃t,cut≤t ∧ t<cut+524288 ∧ report (lifted h b d) t) ↔ d=false := by
  refine (late (Sender.patch (supplied h b d) []) cut).trans ?_
  change trip (lifted h b d)=true ↔ d=false
  rw [samePickup h l,s]
  simp

end Rule30.TrackLyric.Gap
