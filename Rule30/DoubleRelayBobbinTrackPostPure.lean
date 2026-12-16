import Rule30.DoubleRelayBobbinTrackPostMaskRun

/-! Reusing one homogeneous western Courier control. If two launches
in one temporal phase occur at successively farther east sites, the
older courier appears inside the newer control. This fixes its bit by
the unique continuation of a spatially periodic row. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Pure
open TrackChime.Courier
open HiddenTile.Fir (view)
open Routing.Op (LeftEq)
set_option Elab.async false

structure Dispatch (n : Nat) (x : Row) (b : Bool) : Prop where
  left : LeftEq x (control n)
  send : ∀m, 0<m → Port (trip n x m) (control n) b

def dock (x : Row) (t k : Nat) := view (run x t) (160+↑k)

/-- The bit forced by any spatially periodic extension of a control. -/
def Compulsory (n : Nat) (b : Bool) :=
  ∃d : Int,4<d ∧ (∀i : Int,i<0 → control n (i-d)=control n i) ∧ control n (4-d)=b

variable {n : Nat} {x y : Row} {u b c : Bool}

theorem direct (g : Port x (control n) b) : Dispatch n x b :=
  ⟨g.1,fun k _ => travel g k⟩

theorem gated (g : Mask.Pin x (control 0) u b) : Dispatch 0 x (u && b) := by
  have a : Mask.Pin x (load 0 (control 0)) u b :=
    ⟨fun j r => (g.left j r).trans (installed 0 j r),g.one,g.two,g.tag,g.four,g.bit⟩
  have b' : Port (move 0 x) (control 0) (u && b) := Mask.first a
  refine ⟨g.left,?_⟩
  intro m l
  cases m with
  | zero => omega
  | succ m =>
    have e : trip 0 x (m+1)=trip 0 (move 0 x) m := by
      funext i
      rw [trip,Nat.mul_succ,trip,move,HiddenTile.Fir.view_run,←run_add,view,view,view]
      congr 1 <;> omega
    rw [e];exact travel b' m

theorem unique (a : Compulsory n b) (g : Compulsory n c) : b=c := by
  obtain ⟨d,l,m,v⟩ := a
  obtain ⟨e,r,k,w⟩ := g
  exact v.symm.trans (((k (4-d) (by omega)).symm).trans
    ((congrArg (control n) (show 4-d-e=4-e-d by omega)).trans
      ((m (4-e) (by omega)).trans w)))

theorem alongside {a z : Int} (l : a+4<z)
    (h : Port (view x a) (control n) b) (k : LeftEq (view x z) (control n)) :
    Compulsory n b := by
  have w (i : Int) (e : i≤4) : control n (i-(z-a))=view x a i := by
    rw [←k _ (by omega),view,view]
    congr 1 <;> omega
  exact ⟨z-a,by omega,fun i d => (w i (by omega)).trans (h.1 _ d),
    (w 4 (by decide)).trans (window h).2.2.2.2⟩

theorem intercept {t k s r : Nat}
    (e : t%period n=s%period n) (a : t<s) (z : k+4<r)
    (earlier : Dispatch n (dock x t k) b)
    (later : LeftEq (dock x s r) (control n)) :
    Compulsory n b := by
  have fd := Nat.div_add_mod t (period n)
  have gd := Nat.div_add_mod s (period n)
  let m := s/period n-t/period n
  have f : t+period n*m=s := by unfold m;rw [Nat.mul_sub];omega
  have u : 0<m := by
    apply Nat.pos_of_ne_zero
    intro h;rw [h,Nat.mul_zero] at f;omega
  have w : trip n (dock x t k) m=view (run x s) (160+↑k-↑m) := by
    funext i
    rw [trip,dock,HiddenTile.Fir.view_run,←run_add,f,view,view,view]
    congr 1 <;> omega
  have g := earlier.send m u
  rw [w] at g
  unfold dock at later
  exact alongside (by omega) g later

end Rule30.DoubleRelay.Bobbin.Track.Post.Pure
