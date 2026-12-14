import Rule30.ForwardChainChoice

/-!
A chain of old four-cell records, linked by freshly written choices.
The fixed backgrounds are shared. Every sweep revisits all earlier
records. See FORWARD_CHAIN.md.
-/
namespace Rule30.Twin.Dual.Chain
open RingScan

variable (w : Wall) (f : List Bool → Task) (x : List Bool)

def point (w : Wall) (f : List Bool → Task) (x : List Bool) (n r j : Nat) :=
  let t := stamp (f x).program n r
  run ((w.encoding f).row x) t ((t:Int)-↑j)

theorem observed (n r : Nat) :
    point w f x n r=frame (f x).program (f x).select n r := by
  funext j
  rw [point,w.row_eq,Task.tape,on_row]

theorem machine (n : Nat) :
    let p := (f x).program
    let s := (f x).select
    let y := point w f x n
    (∀ r,stamp p n r<stamp p n (r+1)) ∧
    stamp p n (n+5)<stamp p (n+1) 0 ∧
    (∀ i≤n,
      Snapshot (y i) (y (i+1)) (y (i+4)) (y (i+5)) (base p i) (p i) (value p s i) ∧
      y (i+5) (base p (i+1)+4)=y (i+4) (flag p i) ∧
      (∀ m≥n,∀ r,∀ k<(p i).width,
        point w f x m r (base p i+k)=y r (base p i+k))) := by
  dsimp only
  refine ⟨next_time _ _,next_sweep _ _,?_⟩
  intro i h
  rw [observed,observed,observed,observed]
  refine ⟨swept _ _ (by omega),linked _ _ h,?_⟩
  intro m t r k a
  rw [observed,observed]
  exact revisit _ _ t _ _ (Nat.lt_of_lt_of_le (Nat.add_lt_add_left a _) (room _ h r))

theorem physical_flag (p : Program) (s : Bool) (n i : Nat) (v : Bool) (j : Int) :
    let t := stamp p n (i+4)
    row (edited p s n i v) j=
      if j= -(↑(flag p i):Int) then v else run (row (seed p s)) t (j+↑t) := by
  dsimp only
  rw [← RingScan.saved,edited,frame,row,row]
  by_cases h : j>0
  · rw [if_pos h,if_neg (by omega),if_pos h]
  rw [if_neg h,if_neg h,replace]
  split <;> split <;> first | rfl | omega

end Rule30.Twin.Dual.Chain
