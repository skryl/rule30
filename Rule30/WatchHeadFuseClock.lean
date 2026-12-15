import Rule30.WatchHeadFuseRow

/-!
Higher rays never receive information back from lower ones.
Before a first joint activation the next target is reusable
every thirty ticks. At a joint activation its values fifteen
ticks apart stay opposite forever.
-/
namespace Rule30.HeadFuse
open Packet Ruler

def Ready (p : Track) (i : Int) : Prop := ∀ k<i,(p k).high=false

theorem above (p : Track) (i : Int) (h : Ready p i) (j : Int) (a : ray i<j) :
    frame (row p) 15 j=row p j := by
  have r := split j
  have l := indexBound j
  by_cases g : slot j<i
  · have f := full p (slot j)
    rw [changed,if_neg (by rw [h _ g];decide)] at f
    have e := (f _ l).symm.trans (has p (slot j) _ l)
    rwa [←r] at e
  have hi : 209≤index j := by unfold base at r;unfold ray at a;omega
  have e := highCells p (slot j) _ hi l
  rwa [←r] at e

theorem stretch {x : Row} {j : Int} {m : Nat}
    (h : ∀ k≥j,frame x m k=x k) (n t : Nat) (k : Int) (l : j≤k) :
    frame x (m*n+t) k=frame x t k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,Nat.add_comm (m*n) m,Nat.add_assoc,add,same h _ _ l,ih]

theorem later (p : Track) (i : Int) (h : Ready p i) (t : Nat) (j : Int) (a : ray i<j) :
    frame (row p) t j=frame (row p) (t%15) j := by
  have f : ∀ k≥ray i+1,frame (row p) 15 k=row p k :=
    fun k r => above _ _ h k (by omega)
  simpa only [Nat.div_add_mod] using stretch f (t/15) (t%15) j (by omega)

theorem exclusive (p : Track) (i : Int) (h : Ready p i) (t : Nat) (j : Int) (a : ray i<j) :
    ¬Has (frame (row p) t) j 14 marker := by
  intro e
  apply clean p (t%15) (by omega) j
  intro k r
  rw [←later _ _ h _ _ (by omega),e _ r]

theorem constant (p : Track) (i : Int) (h : Ready p i)
    (b : (p i).high=false) (t : Nat) :
    frame (row p) (t+15) (ray i)=frame (row p) t (ray i) := by
  have e := stored p i
  have h' : ∀ k≥ray i,frame (row p) 15 k=row p k := by
    intro k a
    rcases (show ray i=k ∨ ray i<k by omega) with r|r
    · rw [←r,e.2,e.1,b];rfl
    exact above _ _ h _ r
  rw [Nat.add_comm,add,same h' t (ray i) (by omega)]

theorem toggles (p : Track) (i : Int) (h : Ready p i)
    (b : (p i).high=true) (t : Nat) :
    frame (row p) (t+15) (ray i)=(!frame (row p) t (ray i)) := by
  have e := stored p i
  have f : Rightmost (frame (row p) 15) (row p) (ray i) :=
    ⟨by rw [e.2,e.1,b];decide,above _ _ h⟩
  rw [Nat.add_comm,add]
  exact Bool.eq_not_of_ne (front f t).1

theorem cycles (p : Track) (i : Int) (h : Ready p i) (j : Int) (a : ray i≤j) :
    frame (row p) 30 j=row p j := by
  rcases (show ray i=j ∨ ray i<j by omega) with r|r
  · rw [←r,show 30=15+15 by decide]
    cases b : (p i).high with
    | false => rw [constant _ _ h b, (stored p i).2,(stored p i).1,b];rfl
    | true => rw [toggles _ _ h b,(stored p i).2,(stored p i).1,b];rfl
  rw [later _ _ h _ _ r,show 30%15=0 by decide,origin]

theorem repeated (p : Track) (i : Int) (h : Ready p i)
    (n t : Nat) (j : Int) (a : ray i≤j) :
    frame (row p) (30*n+t) j=frame (row p) t j :=
  stretch (cycles p i h) n t j a

theorem emitted (p : Track) (i : Int) (h : Ready p i)
    (b : (p i).high=true) (n : Nat) :
    Has (frame (row p) (30*n+15)) (ray i) 14 marker := by
  intro k a
  rw [repeated _ _ h _ _ _ (by omega)]
  exact trip p i b k a

end Rule30.HeadFuse
