import Rule30.ForwardLoomBarrier

/-! The pulse reaches every prescribed block boundary even under
unlimited variation to the east of one fixed physical site. -/
namespace Rule30.ForwardLoom.Barrier
open HiddenTile Weave
open Ruler (frame)

structure Stage (X : Nat → Row) (B : Int) (a : Nat) (j : Int) (s : Bool) (bs : List Block) : Prop where
  live : Hot (moving X a) j s bs
  model : Hot (frame (X 0) a) j s bs
  far : j+↑a+823≤B

variable {X : Nat → Row} {B j : Int} {s : Bool} {bs : List Block}
    {a t : Nat} {b : Block}

theorem Safe.first (h : Safe X B) (v : Loaded (X 0) j bs) (e : X 0 (j+957)=s)
    (l : j+1548≤B) : Stage X B (wait s) j s bs := by
  have f : wait s≤725 := by cases s <;> decide
  exact ⟨h.launch v e l,v.launch e,by omega⟩

theorem Stage.next (w : Stage X B a j s (b::bs)) (h : Safe X B) :
    Stage X B (a+delay b s) (j-↑(span b)) (shift b s) bs := by
  have g := gap b s
  have v := w.far
  have f := (Scale.slower b s).1
  exact ⟨h.heat w.live.step (by omega),by rw [Ruler.add];exact w.model.step,by omega⟩

theorem Stage.matching (w : Stage X B a j s bs) (h : Safe X B)
    (l : t≤time bs s) (i : Nat) (u : i<2) (e : t=time bs s → i=0) :
    moving X (a+t) (j-↑(width bs)+↑i)=frame (X 0) (a+t) (j-↑(width bs)+↑i) := by
  induction bs generalizing a j s t with
  | nil =>
    rw [time] at l
    have tq : t=0 := by omega
    have g := e tq
    rw [tq,g,Nat.add_zero,width,Int.natCast_zero,Int.sub_zero,Int.add_zero]
    simpa using (w.live.2 0 (by decide)).trans (w.model.2 0 (by decide)).symm
  | cons b bs ih =>
    rw [time] at l e
    by_cases g : delay b s≤t
    · have d := ih (w.next h) (t:=t-delay b s) (by omega) (by intro k;apply e;omega)
      rw [show a+delay b s+(t-delay b s)=a+t by omega] at d
      rw [width,show j-↑(span b+width bs:Nat)+↑i=j-↑(span b)-↑(width bs)+↑i by omega]
      exact d
    have f : t<time (b::bs) s := by rw [time];omega
    have d := w.far
    have z := gap b s
    rw [h.cone _ _ _ (by rw [width];omega),Ruler.add]
    exact (w.live.idle f i u).trans (w.model.idle f i u).symm

theorem Safe.bottom (h : Safe X B) (v : Loaded (X 0) j bs) (e : X 0 (j+957)=s)
    (l : j+1548≤B) (g : t≤duration bs s) (i : Nat) (u : i<2)
    (d : t=duration bs s → i=0) :
    moving X t (j-↑(width bs)+↑i)=frame (X 0) t (j-↑(width bs)+↑i) := by
  by_cases p : wait s≤t
  · rw [duration] at g d
    have z := (h.first v e l).matching h (t:=t-wait s) (by omega) i u
      (by intro k;apply d;omega)
    rwa [Nat.add_sub_of_le p] at z
  have w : wait s≤725 := by cases s <;> decide
  rw [moving,frame,←Nat.zero_add t,h.window _ _ _ (by omega),Nat.zero_add]

end Rule30.ForwardLoom.Barrier
