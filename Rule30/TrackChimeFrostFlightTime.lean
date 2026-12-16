import Rule30.TrackChimeFrostFlightSingle

/-! Advancing and translating a finite seed preserves all flight
predicates after subtracting the initial age. -/
namespace Rule30.TrackChime.Frost.Flight
open HiddenTile.Ivy.Fifo (Word)
open Divider (origin Wire Train)
set_option Elab.async false
set_option maxHeartbeats 500000

variable (x : Row) (s : Nat)

theorem shift (t : Nat) (i : Int) :
    run (Ruler.frame x s) t i=run x (s+t) (↑s+i) := by
  have a := congrFun (Ruler.add x s t) (i-↑t)
  rw [Ruler.frame,Ruler.frame,Int.sub_add_cancel,show i-↑t+↑(s+t:Nat)=↑s+i by omega] at a
  exact a.symm

theorem shiftLeft (n k : Nat) : left (Ruler.frame x s) n k=left x (s+n) k := by
  rw [left,left,shift,Nat.add_assoc,show ↑s+west n k=west (s+n) k by unfold west;omega]

theorem shiftRight (n k : Nat) : right (Ruler.frame x s) n k=right x (s+n) k := by
  rw [right,right,shift,Nat.add_assoc,show ↑s+(west n k+1)=west (s+n) k+1 by unfold west;omega]

theorem shiftEcho (n j d : Nat) : echo (Ruler.frame x s) n j d=echo x (s+n) j d := by
  rw [echo,echo,shift,←Nat.add_assoc,←Nat.add_assoc,show ↑s+lane n j d=lane (s+n) j d by
    unfold lane;omega]

theorem shiftReach (n j : Nat) :
    reaches (Ruler.frame x s) n j ↔ reaches x (s+n) j := by
  simp only [reaches,travels,pair,shiftLeft,shiftRight]

theorem shiftFail (n j : Nat) :
    fails (Ruler.frame x s) n j ↔ fails x (s+n) j := by
  simp only [fails,shiftReach,shiftEcho]

theorem shiftReply (n m j : Nat) :
    Reply (Ruler.frame x s) free j n m ↔ Reply x free j (s+n) (s+m) := by
  simp only [Reply,shiftFail,passes,shiftReach,shiftEcho,free,Nat.add_lt_add_iff_left]
  constructor
  · rintro ⟨a,b,c,d,e⟩
    refine ⟨a,b,c,d,fun u l h _ => ?_⟩
    rw [show u=s+(u-s) by omega]
    exact e (u-s) (by omega) (by omega) True.intro
  rintro ⟨a,b,c,d,e⟩
  exact ⟨a,b,c,d,fun u l h _ => e (s+u) (by omega) (by omega) True.intro⟩

end Rule30.TrackChime.Frost.Flight
