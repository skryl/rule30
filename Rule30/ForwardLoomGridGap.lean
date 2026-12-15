import Rule30.ForwardLoomGridDifference

/-! Relative to a reference word with a longer first U run, the
order of the first discrepancy separates into two summands. -/
namespace Rule30.ForwardLoom.Grid
open Rotor.Front.Pair.Compass.Pulse (Word)
open Rotor.Front.Pair.Compass.Queue (launch limit)
open Rotor.Front.Pair.Compass.Queue renaming body → digit
open Spark.Source (group U V groupSize join)

def gap (n i j : Nat) := 3*(span n i+4*scale j)+1
def start (n i j : Nat) := launch 0 (input n i j)
def diag (n i : Nat) := start n i i
def refStart (n i : Nat) := launch 0 (blank n i)
def above (n i j : Nat) := edge n i++group true (2*scale j)

variable (n : Nat) {i j : Nat}

theorem gaps (h : i≤n) (j : Nat) :
    gap n i j+24*scale i=192*scale n+12*scale j+1 := by
  have := le n h;unfold gap span base count;omega

theorem depth (h : i≤n) (j : Nat) : 4≤gap n i j := by
  have a := gaps n h j;have := le n h;have := pos n;omega

theorem narrow (h : i≤n) (l : j≤n) : gap n i j+4≤3*index n i := by
  have a := gaps n h j;have := le n l;have := pos n;unfold index;omega

theorem split (h : i≤n) (l : j≤n) (a : j≠i) : gap n i j≠gap n j j := by
  have u := gaps n h j;have v := gaps n l j
  have := pos i;have := pos j
  rcases Nat.lt_or_gt_of_ne a with d|d
  · have := jump d;omega
  have := jump d;omega

theorem common (i : Nat) (l : j≤n) :
    ∃u v,input n i j=above n i j++(V++u) ∧ blank n i=above n i j++(U++v) := by
  have a := pos n;have b := le n l
  have p : ∃u,center n (scale j)=group true (2*scale j)++(V++u) := by
    rw [center,show 16*scale n-4*scale j=(16*scale n-4*scale j-1)+1 by omega,group.eq_2]
    exact ⟨_,by rw [List.append_assoc];rfl⟩
  have q : ∃v,center n (4*scale n)=group true (2*scale j)++(U++v) := by
    rw [center,show 2*(4*scale n)=2*scale j+((8*scale n-2*scale j-1)+1) by omega,join,
      group.eq_2,List.append_assoc,List.append_assoc]
    exact ⟨_,rfl⟩
  obtain ⟨u,e⟩ := p;obtain ⟨v,f⟩ := q
  exact ⟨u++endRun n i,v++endRun n i,by simp only [input,batch,above,e,List.append_assoc],
    by simp only [blank,batch,above,f,List.append_assoc]⟩

theorem cut (h : i≤n) (l : j≤n) : Difference (gap n i j) (start n i j) (refStart n i) := by
  obtain ⟨u,v,e,f⟩ := common n i l
  have a := Spark.Source.gap (above n i j) u v
  have p : limit 0 (above n i j)+1=gap n i j := by
    rw [limit,above,List.length_append,edgeSize n h,groupSize,gap];omega
  dsimp only at a
  rw [p,←e,←f] at a
  exact ⟨32*digit v,7+32*digit u,a,by omega,by omega⟩

end Rule30.ForwardLoom.Grid
