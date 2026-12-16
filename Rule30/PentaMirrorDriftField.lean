import Rule30.PentaMirrorDriftPlan

/-! The chunks form a complete bi-infinite orbit for any assignment
of landing bits. Both the phase and layout recur in space. -/
namespace Rule30.Penta.Mirror.Drift
set_option Elab.async false
set_option maxRecDepth 4096

set_option maxHeartbeats 1500000 in
theorem within (k : Int) (b : Bool) (t : Nat) {j : Int} (l : 0<j) (h : j<len k) :
    (segment k b t j).fits (segment k b t (j-1)) := by
  have := bounds k
  unfold segment
  (repeat' split) <;> first | omega | simp [Piece.fits,width,east,chunk] <;> omega

theorem across (k : Int) (b c : Bool) (t : Nat) :
    (segment (k+1) b (t+offset (k+1)) 0).fits
      (segment k c (t+offset k) (len k-1)) := by
  have := bounds k
  unfold segment
  rw [if_pos (by decide),if_neg (by omega),if_neg (by omega),if_neg (by omega),
    if_neg (by omega),if_neg (by omega),if_neg (by omega)]
  right
  refine ⟨rfl,by simp,?_⟩
  simp [east,chunk,HiddenTile.clock,adjust]

def field (f : Int → Bool) (t : Nat) (i : Int) :=
  let u := (t:Int)-i
  let k := rank u
  segment k (f k) (t+offset k) (u-head k)

def surface (f : Int → Bool) (t : Nat) : Row := fun i => (field f t i).bit

theorem live (f : Int → Bool) (t : Nat) (i : Int) : (field f t i).valid := by
  have := index (↑t-i)
  exact good _ _ _ (by omega) (by omega)

theorem near (f : Int → Bool) (t : Nat) (i : Int) :
    (field f t i).fits (field f t (i+1)) := by
  let u := (t:Int)-i
  let k := rank u
  have a : head k≤u ∧ u<head k+len k := index u
  simp only [field,show (t:Int)-(i+1)=u-1 by unfold u;omega]
  by_cases e : u=head k
  · have v := ordered (k-1)
    rw [show k-1+1=k by omega] at v
    have z : 0<len (k-1) := by unfold len;omega
    rw [rankOf (u-1) (k-1) (by omega) (by omega),
        show (t:Int)-i-head (rank ((t:Int)-i))=0 by change u-head k=0;omega,
        show u-1-head (k-1)=len (k-1)-1 by omega]
    have y := across (k-1) (f k) (f (k-1)) t
    rw [show k-1+1=k by omega] at y
    exact y
  have l : 0<u-head k := by omega
  rw [rankOf (u-1) k (by omega) (by omega),show u-1-head k=u-head k-1 by omega]
  exact within (j:=u-head k) k (f k) (t+offset k) l (by omega)

theorem full (f : Int → Bool) (t : Nat) : step (surface f t)=surface f (t+1) := by
  funext i
  have e := motion (live f t) (near f t) (i-1)
  rw [show i-1+1=i by omega] at e
  have a : field f (t+1) i=(field f t (i-1)).next := by
    simp only [field,show ↑(t+1:Nat)-i=(t:Int)-(i-1) by omega]
    rw [Nat.add_right_comm]
    exact (timing _ _ _ _).2
  change step _ i=(field f (t+1) i).bit
  rw [a]
  exact e

end Rule30.Penta.Mirror.Drift
