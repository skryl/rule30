import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderTail

/-! An inverse step synchronizes on every shift of the periodic wall
within fifteen sites, regardless of the prescribed command. Therefore
the instruction compiler only changes a finite interval. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order
open Carrier (ray Agree)
open Commands (Op back back_at)

def Far (x : Row) (k : Nat) (s : Int) :=
  ∀i : Nat, k≤i → x (-↑i)=wall (s-↑i)

private theorem sync (s : Int) (u v : Op) (m : Nat) (h : 15≤m) :
    back (fun i : Nat => wall (s-↑i)) u m=back (fun i : Nat => wall (s-↑i)) v m := by
  have table (j : Fin 14) (a b : Bool) :
      back (fun i : Nat => wall (↑j.val-↑i)) (a,b) 15=
      back (fun i : Nat => wall (↑j.val-↑i)) (false,false) 15 := by
    decide +revert +kernel
  let z : Fin 14 := ⟨(s%14).toNat,by omega⟩
  have f : (z.val:Int)=s%14 := by change ↑(s%14).toNat=s%14;omega
  have same : (fun i : Nat => wall (s-↑i))=(fun i : Nat => wall (↑z.val-↑i)) := by
    funext i
    exact periodic _ _ (by omega)
  rw [same]
  induction h with
  | refl => exact (table z u.1 u.2).trans (table z v.1 v.2).symm
  | step _ ih => rw [back,back,ih f same]

theorem earlier {x : Row} {k : Nat} {s : Int} (h : Far (ray x 1) k (s+8)) :
    Far x (k+15) s := by
  intro j l
  let y := fun i : Nat => wall (s+8-↑k-↑i)
  have left (i : Nat) : ray x 1 (-↑(k+i))=y i := by
    rw [h _ (Nat.le_add_right _ _),show s+8-↑(k+i:Nat)=s+8-↑k-↑i by omega]
  have right (i : Nat) : ray (shift wall s) 1 (-↑(k+i))=y i := by
    rw [translate,shift,drift,show s+ -↑(k+i:Nat)+8*↑(1:Nat)=s+8-↑k-↑i by omega]
  have e := (back_at x k y left (j-k)).trans
    ((sync _ _ _ _ (by omega)).trans (back_at _ k y right (j-k)).symm)
  rw [Nat.add_sub_of_le (show k≤j by omega)] at e
  exact congrArg Prod.snd e

private theorem reverse {x : Row} {k : Nat} {s : Int} (n : Nat)
    (h : Far (ray x n) k (s+8*↑n)) : Far x (k+15*n) s := by
  induction n generalizing k with
  | zero =>
    rw [show ray x 0=x by funext i;simp [ray,Rule30.run],Int.natCast_zero,
      Int.mul_zero,Int.add_zero] at h
    exact h
  | succ n ih =>
    rw [Carrier.add,show s+8*↑(n+1:Nat)=s+8*↑n+8 by omega] at h
    rw [show k+15*(n+1)=k+15+15*n by omega]
    exact ih (earlier h)

theorem programWall (cs : List Cell) :
    Far (tape cs) (14+15*ticks cs) (-2*↑cs.length-8*↑(ticks cs)) := by
  induction cs with
  | nil =>
    intro i l
    rw [ticks] at l ⊢
    rw [tape,terminal,if_neg (by omega)]
    exact periodic _ _ (by simp)
  | cons c cs ih =>
    have g : Agree 0 (ray (tape (c::cs)) c.ticks) (shift (tape cs) (-2)) := by
      have f : Agree 0 (tape (c::cs)) (lay c.program (shift (tape cs) (-2))) :=
        fun _ _ => rfl
      rw [←duration]
      exact (read f).1
    rw [ticks,List.length_cons,show 14+15*(c.ticks+ticks cs)=14+15*ticks cs+15*c.ticks by omega]
    apply reverse c.ticks
    intro i l
    rw [g _ (by omega),shift,show (-2:Int)+ -↑i= -↑(i+2:Nat) by omega,
      ih (i+2) (by omega)]
    exact periodic _ _ (by omega)

end Rule30.WriteChain.Strip.Head.Train.Compare.Order
