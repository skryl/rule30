import Rule30.WatchHeadRomCount

/-!
The terminal test and the return count start from the same row.
The test finishes during the first thirty-two returns. Only the
presence or absence of a surviving suffix chooses the count.
-/
namespace Rule30.HeadRom
open Rotor.Front.Pair.Compass.Pulse (Word)
open HeadPilot (q)

def Write (x : Row) (a : Option Counts) (t : Nat) : Prop :=
  match a with
  | none => t=0
  | some c =>
    if x 12 then ∃ j,j≤t ∧ q.touch x (5*j) ∧ Cycles j c.fresh x t else
      ∃ k,k≤t ∧ (∃ u,u≤t ∧ Terminal x (k+1) u) ∧ Cycles k c.suffix x t

theorem target (j : Nat) {w : Word} (h : w≠[]) : slot j w+1=j+w.length := by
  have : 0<w.length := by cases w <;> simp_all
  unfold slot;omega

theorem reached (d : Deck) (j : Nat) {w v : Word} (h : w≠[]) (e : v≠[]) :
    ∃ u,u≤duration j w v ∧ Terminal (row d j w) (slot j w+1) u := by
  obtain ⟨t,a,z⟩ := terminal d j w h
  rw [←target j h,grow] at a
  rw [target j h]
  refine ⟨t,Nat.le_trans (Nat.le_of_lt a) ?_,z⟩
  rw [duration,count,if_neg h]
  exact Nat.mul_le_mul_left _ (ample v e)

set_option maxRecDepth 4096 in
theorem timed (d : Deck) (j : Nat) (w v : Word) (t : Nat) :
    Write (row d j w) (table v) t ↔ t=duration j w v := by
  by_cases e : v=[]
  · have g : count w []=0 := by rw [count];split <;> rfl
    rw [e,table,if_pos rfl,Write,duration,g,Nat.mul_zero]
  have l := timeBound j w v e
  rw [table,if_neg e,Write,empty]
  by_cases z : w=[]
  · subst w
    rw [if_pos (show ([]:Word).isEmpty=true by rfl)]
    constructor
    · rintro ⟨k,_,h,g⟩
      have f := q.unique h (touch d j [])
      obtain rfl : k=j := by omega
      rw [row,cycles] at g
      exact g
    rintro rfl
    exact ⟨j,Nat.le_of_lt l,touch d j [],(cycles d j (number v 1) (launch j []) (duration j [] v)).mpr rfl⟩
  have a : w.isEmpty≠true := by simpa using z
  rw [if_neg a]
  constructor
  · rintro ⟨k,_,⟨u,_,h⟩,g⟩
    have f := address h
    have y := target j z
    rw [duration,count,if_neg z,show slot j w=k by omega]
    rw [row] at g
    exact (cycles d k (number v 2) (launch j w) t).mp g
  rintro rfl
  refine ⟨slot j w,Nat.le_of_lt l,reached d j z e,(cycles d (slot j w) (number v 2) (launch j w) (duration j w v)).mpr ?_⟩
  rw [duration,count,if_neg z]

theorem write (d : Deck) (j : Nat) (w v : Word) :
    q.after (row d j w) (duration j w v)=row d j (w++v) := by
  rw [row,tick,appended,row]

theorem returnBand (d : Deck) (j : Nat) (w v : Word) :
    q.matchesAt (row d j (w++v)) (row d j w) (5*slot j w)=true := by
  rw [←write]
  exact retained ((cycles d (slot j w) (count w v) (launch j w) (duration j w v)).mpr rfl)

end Rule30.HeadRom
