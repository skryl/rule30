import Rule30.DoubleRelayBobbinTrackPostSeamTrace
import Rule30.DoubleRelayBobbinTrackPostSeamPeriod

/-! Two cells suffice. For each candidate period p, compare the
first cell beyond the courier's match with the cell pq farther
east, where q is a period of the endless control. Then pull this
disagreement back through the light cone. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Seam
open TrackChime
open TrackChime.Courier
open HiddenTile.Fir (view)
open HiddenTile.Birch (Exterior)
set_option Elab.async false
set_option maxHeartbeats 1200000

def point (k : Nat) := seam k+offset
def supply (k : Nat) := prepare 0 k Sink.west

def Match (x : Row) (t : Nat) (s : Int) (k : Nat) (j : Int) :=
  run x t (s+j)=supply k j

def Band (x : Row) (t : Nat) (s : Int) (k : Nat) :=
  ∀j : Int,seam k-20002≤j → j<0 → Match x t s k j

variable {a q p k t : Nat} {x : Row} {s : Int}

theorem negative : point k<0 := by
  have h := range.2
  unfold point seam
  omega

theorem inner (j : Int) (l : point k<j) (r : j<0) :
    supply k j=control 0 j := by
  have a := after k j l
  simpa only [go,endless,initial,if_pos r] using a

theorem difference (e : Exterior (control 0) a q) (u : 0<p) (v : 0<q)
    (h : point k+↑(p*q:Nat)< -↑a) :
    supply k (point k)≠supply k (point k+↑(p*q:Nat)) := by
  have r := Nat.mul_pos u v
  have g := scale e p
  rw [Nat.mul_comm] at g
  have w := whole g _ h
  rw [Int.add_sub_cancel] at w
  rw [inner (point k+↑(p*q:Nat)) (by omega) (by omega),←w]
  exact track k

theorem pair (e : Exterior (control 0) a q) (u : 0<p) (v : 0<q)
    (h : point k+↑(p*q:Nat)< -↑a)
    (f : Match x t s k (point k)) (g : Match x t s k (point k+↑(p*q:Nat))) :
    run x t (s+point k)≠run x t (s+point k+↑(p*q:Nat)) := by
  rw [Int.add_assoc,f,g]
  exact difference e u v h

theorem band (e : Exterior (control 0) a q) (u : 0<p) (v : 0<q)
    (h : point k+↑(p*q:Nat)< -↑a) (b : Band x t s k) :
    run x t (s+point k)≠run x t (s+point k+↑(p*q:Nat)) := by
  have r : seam k-20002≤point k := by unfold point;have := range.1;omega
  exact pair e u v h (b _ r negative) (b _ (by omega) (by omega))

theorem broken {j : Int} (f : run x t j≠run x t (j+↑(p*q:Nat))) :
    ∃i : Int,j-↑t≤i ∧ i+↑p≤j+↑t+↑(p*q:Nat) ∧ x i≠x (i+↑p) := by
  apply Classical.byContradiction
  intro h
  have g : run x t j=run (view x (↑(p*q:Nat))) t j := by
    apply light_cone
    intro i l r
    have y (n : Nat) (d : n≤q) : x i=x (i+↑(p*n:Nat)) := by
      induction n with
      | zero => simp
      | succ n ih =>
        have e := Nat.mul_le_mul_left p d
        rw [Nat.mul_succ] at e ⊢
        refine (ih (by omega)).trans ?_
        rw [show i+↑(p*n+p:Nat)=i+↑(p*n:Nat)+↑p by omega]
        exact Classical.byContradiction fun a=>h ⟨_,by omega,by omega,a⟩
    rw [view,Int.add_comm]
    exact y q (Nat.le_refl _)
  rw [HiddenTile.Fir.view_run,view,Int.add_comm] at g
  exact f g

theorem obstruction (e : Exterior (control 0) a q) (u : 0<p) (v : 0<q)
    (h : point k+↑(p*q:Nat)< -↑a) (b : Band x t s k) :
    ∃i : Int,s+point k-↑t≤i ∧ i+↑p≤s+point k+↑t+↑(p*q:Nat) ∧ x i≠x (i+↑p) :=
  broken (band e u v h b)

end Rule30.DoubleRelay.Bobbin.Track.Post.Seam
