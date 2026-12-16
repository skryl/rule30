import Rule30.DoubleRelayBobbinTrackPostPure
import Rule30.DoubleRelayBobbinTrackPostSeamPeriod

/-! In a sufficiently deep flight, a finite strip of a homogeneous
Courier is already enough to force its whole western control. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Pure
open TrackChime.Courier
open HiddenTile.Birch (Exterior)
open HiddenTile.Fir (view)
open Routing.Op (LeftEq)
set_option Elab.async false

def Band (n : Nat) (x : Row) (t k : Nat) (b : Bool) :=
  ∃ y : Row, Dispatch n y b ∧
    ∀i : Int, -↑((period n+1)*k:Nat)≤i → dock x t k i=y i

def Tail (x : Row) := ∃a p,0<p ∧ Exterior x a p

variable {n : Nat} {x y : Row} {u b : Bool} {t k : Nat}

def patch (n : Nat) (r : Row) : Row := fun i => if i<0 then control n i else r i

theorem kept (h : LeftEq (dock x t k) (prepare n k y)) :
    ∀i : Int, -↑((period n+1)*k:Nat)≤i → dock x t k i=patch n (dock x t k) i := by
  intro i l
  rw [patch]
  split
  · next m =>
    rw [h i m,TrackChime.Courier.control,if_pos m]
    apply stable _ _ _ _ m (by omega)
    have e := Nat.mod_lt (-i).toNat (show 0<period n+1 by omega)
    have v := Nat.div_add_mod (-i).toNat (period n+1)
    rw [Nat.mul_succ]
    omega
  rfl

theorem untouched {z : Row} {i : Int} (r : 0≤i) : patch n z i=z i := if_neg (by omega)

theorem ordinary (g : Port (dock x t k) (prepare n k y) b) : Band n x t k b := by
  refine ⟨patch n (dock x t k),direct ⟨fun _ l => if_pos l,?_⟩,kept g.1⟩
  intro j l
  rw [untouched (by omega)]
  exact g.2 j l

theorem masked (g : Mask.Pin (dock x t k) (prepare 0 k y) u b) :
    Band 0 x t k (u && b) := by
  refine ⟨patch 0 (dock x t k),gated ⟨fun _ l => if_pos l,?_,?_,?_,?_,?_⟩,kept g.left⟩
  · rw [untouched (by decide),g.one]
  · rw [untouched (by decide),g.two]
  · rw [untouched (by decide),g.tag]
  · rw [untouched (by decide),g.four]
  rw [untouched (by decide),g.bit]

theorem stretch {a p c q : Nat} (h : Exterior x a p) (g : Exterior (control n) c q)
    (l : 0<p) (r : 0<q) (s : a+t+160+c+p*q≤period n*k) (f : Band n x t k b) :
    Dispatch n (dock x t k) b := by
  obtain ⟨z,w,e⟩ := f
  have u : Exterior (dock x t k) (a+t+(160+k)) p := by
    rw [dock,show (160:Int)+↑k=↑(160+k:Nat) by omega]
    exact Seam.rebase (Seam.forward h t) (160+k)
  have m := Seam.extend u g l r (-(a+t+(160+k)+c:Int)-1) (by omega) (by omega)
    (fun i l r => (e i (by rw [Nat.add_mul,Nat.one_mul];omega)).trans (w.left i (by omega)))
  have eq : dock x t k=z := by
    funext i
    by_cases o : -(↑((period n+1)*k:Nat):Int)≤i
    · exact e i o
    rw [Nat.add_mul,Nat.one_mul] at o
    exact (m i (by omega)).trans (w.left i (by omega)).symm
  rwa [eq]

theorem eventual (f : Tail x) (n : Nat) :
    ∃M,∀t k b,t+M≤period n*k → Band n x t k b → Dispatch n (dock x t k) b := by
  obtain ⟨a,p,l,u⟩ := f
  obtain ⟨c,q,r,_,g⟩ := exterior n
  exact ⟨a+160+c+p*q, fun _ _ _ s h => stretch u g l r (by omega) h⟩

end Rule30.DoubleRelay.Bobbin.Track.Post.Pure
