import Rule30.TrackSpoolSpindleThread

/-!
The 12-phase effective pair recovers any chosen finite western stock.
The inverse depends only on the stock and the time budget. Cells farther
west are unrestricted, so a second bank can immediately follow it.
-/
namespace Rule30.TrackSpool.Spindle.Thread
open HiddenTile.Restart (ladder rewind)
open StripPlan (Part bits)
open Ruler (frame)
set_option maxHeartbeats 3000000

def loaded (x : Row) (j : Int) (d : Nat) (ps : List Part) :=
  ∀i,i<StripPlan.width ps → x (j-1-↑i)=rewind tone 0 d (bits ps) i

private theorem equivalent (q : Fin 4) (y : Nat → Bool) (i : Nat) :
    ladder q.val y (i+1)=ladder (eff q.val) y (i+1) := by
  induction i with
  | zero =>
    exact (by decide : ∀q : Fin 4,∀b : Bool,
      HiddenTile.Station.prepend (q.val.testBit 0,q.val.testBit 1) b =
      HiddenTile.Station.prepend ((eff q.val).testBit 0,(eff q.val).testBit 1) b) q (y 0)
  | succ i ih => rw [ladder,ih];rfl

variable {x : Row} {j : Int} {d t : Nat} {ps : List Part}

private theorem restored {y : Nat → Bool} (h : Before x j 0 d)
    (z : ∀i : Nat,x (j-↑i-1)=rewind tone 0 d y i) :
    ∀i : Nat,frame x d (j-↑i-1)=y i := by
  have a (r u : Nat) (e : r+u=d) :
      ∀i : Nat,frame x r (j-↑i-1)=rewind tone r u y i := by
    induction r generalizing u with
    | zero => rw [Ruler.origin,show u=d by omega];exact z
    | succ r ih =>
      obtain ⟨q,b,v⟩ := h r (by omega)
      rw [Nat.zero_add] at v
      apply HiddenTile.Restart.recover b (y:=rewind tone (r+1) u y)
      intro i
      rw [equivalent,v,ih (u+1) (by omega)]
      rfl
  exact a d 0 rfl

theorem unwind {m : Nat} {v : Nat → Bool}
    (z : ∀i,i<m → x (j-1-↑i)=rewind tone 0 d v i) (h : Before x j 0 d) :
    ∀i,i<m → frame x d (j-1-↑i)=v i := by
  let u := j-↑(m)
  let y : Row := fun r => if r<u then rewind tone 0 d v (j-r-1).toNat else x r
  have f := Ruler.same (x:=y) (y:=x) (a:=u) (fun r l => if_neg (by omega))
  have g : Before y j 0 d := by
    intro i l
    obtain ⟨q,b,v⟩ := h i l
    refine ⟨q,?_,v⟩
    intro r m
    rw [f _ _ (by unfold u;omega),b _ m]
  have a : ∀i : Nat,y (j-↑i-1)=rewind tone 0 d v i := by
    intro i
    rw [show j-↑i-1=j-1-↑i by omega]
    unfold y
    split
    · rw [show (j-(j-1-↑i)-1).toNat=i by omega]
    exact z _ (by unfold u at *;omega)
  intro i l
  rw [←f _ _ (by unfold u;omega),show j-1-↑i=j-↑i-1 by omega,restored g a]

theorem loaded.ready (z : loaded x j d ps) (h : Before x j 0 d) :
    StripPlan.Ready (frame x d) j ps :=
  unwind z h

theorem compose (p k d : Nat) (v : Nat → Bool) :
    rewind tone p (k+d) v=rewind tone p k (rewind tone (p+k) d v) := by
  induction k generalizing p with
  | zero => rw [Nat.zero_add,Nat.add_zero,rewind]
  | succ k ih =>
    rw [show k+1+d=k+d+1 by omega,rewind,rewind,ih,show p+1+k=p+(k+1) by omega]

theorem skip (p d : Nat) (v : Nat → Bool) :
    rewind tone (p+60) d v=rewind tone p d v := by
  induction d generalizing p with
  | zero => rfl
  | succ d ih =>
    rw [rewind,rewind,show p+60+1=p+1+60 by omega,ih,
      show tone (p+60)=tone p by unfold tone;rw [show (p+60)%12=p%12 by omega]]

theorem loaded.wait (z : loaded x j (60+d) ps) (h : Before x j 0 60) :
    loaded (frame x 60) j d ps := by
  apply unwind _ h
  intro i l
  have e := z i l
  rw [compose 0 60 d,skip] at e
  exact e

theorem Before.join (h : Before x j 0 d) (m : d%12=0) (g : Before (frame x d) j 0 t) :
    Before x j 0 (d+t) := by
  intro i l
  by_cases a : i<d
  · exact h i a
  have z := g (i-d) (by omega)
  rw [←Ruler.add,Nat.add_sub_of_le (by omega)] at z
  unfold Border tone at *
  rwa [show (0+i)%12=(0+(i-d))%12 by omega]

end Rule30.TrackSpool.Spindle.Thread
