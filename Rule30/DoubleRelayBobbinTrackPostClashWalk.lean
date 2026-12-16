import Rule30.DoubleRelayBobbinTrackPostClashPull

/-! The western reconstruction works on irregular traces. An observer
can take any eastward steps and westward steps of at most one cell,
provided it falls arbitrarily far behind the right causal ray. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Bell.Clash
open HiddenTile.Fir (view)
open Diagonal.Packets.Spatial
open Diagonal.Packets.Ground (right)
set_option Elab.async false

variable {x y : Row} {d : Int}

/-- A pair read along a path whose light cone covers the west. -/
structure Walk (w : Nat → Int) : Prop where
  speed : ∀n,w n≤w (n+1)+1
  reach : ∀i : Int,∃n,w n-↑n≤i

theorem peel {L : Int} (pair : x d=y d ∧ x (d+1)=y (d+1))
    (next : ∀j,L≤j → j≤d → Rule30.step x j=Rule30.step y j)
    (i : Int) (l : L-1≤i) (r : i≤d+1) : x i=y i := by
  have f (k : Nat) : ∀j,L-1≤j → d-↑k≤j → j≤d+1 → x j=y j := by
    induction k with
    | zero =>
      intro j _ p q
      rcases (show j=d ∨ j=d+1 by omega) with h|h
      · rw [h,pair.1]
      rw [h,pair.2]
    | succ k ih =>
      intro j a b c
      by_cases u : d-↑k≤j
      · exact ih _ a u c
      have h := next (j+1) (by omega) (by omega)
      rw [Rule30.step,Rule30.step,localRule,localRule,Int.add_sub_cancel,
        ih (j+1) (by omega) (by omega) (by omega),
        ih (j+1+1) (by omega) (by omega) (by omega)] at h
      exact Bool.xor_left_inj.mp h
  exact f (d-i).toNat i l (by omega) r

theorem sweep (w : Nat → Int) (s : ∀n,w n≤w (n+1)+1)
    (n : Nat) (pairs : ∀m≤n,run x m (w m)=run y m (w m) ∧
      run x m (w m+1)=run y m (w m+1))
    (i : Int) (l : w n-↑n≤i) (r : i≤w 0+1) : x i=y i := by
  induction n generalizing w x y i with
  | zero =>
    rcases (show i=w 0 ∨ i=w 0+1 by omega) with h|h
    · rw [h];exact (pairs 0 (by omega)).1
    rw [h];exact (pairs 0 (by omega)).2
  | succ n ih =>
    apply peel (x:=x) (y:=y) (L:=w (n+1)-↑n) (d:=w 0)
      (pairs 0 (by omega)) _ i (by omega) r
    intro j p q
    apply ih (fun k => w (k+1)) (fun m => s (m+1)) _ _ p (Int.le_trans q (s 0))
    intro m u
    have h := pairs (m+1) (by omega)
    rw [Nat.add_comm m,run_add,run_add,Nat.add_comm 1 m] at h
    exact h

variable {w : Nat → Int}

theorem recover (g : Walk w) (s t : Nat) (b : Int)
    (pairs : ∀m,run x (s+m) (w m)=run y (t+m) (b+w m) ∧
      run x (s+m) (w m+1)=run y (t+m) (b+w m+1)) :
    ∀i≤w 0,run x s i=run y t (b+i) := by
  intro i l
  obtain ⟨n,a⟩ := g.reach i
  apply sweep (y:=view (run y t) b) w g.speed n _ i a (by omega)
  intro m _
  rw [HiddenTile.Fir.view_run,view,view,←run_add,←run_add,←Int.add_assoc]
  exact pairs m

theorem inherit (g : Walk w) (f : Finite y) (s t : Nat) (b : Int)
    (pairs : ∀m,run x (s+m) (w m)=run y (t+m) (b+w m) ∧
      run x (s+m) (w m+1)=run y (t+m) (b+w m+1)) : Finite x := by
  apply (invariant x s).mp
  apply tail (d:=w 0) (e:=b+w 0) ((invariant y t).mpr f)
  rw [Int.add_sub_cancel]
  exact recover g s t b pairs

theorem fixedWalk (d : Int) : Walk (fun _ => d) :=
  ⟨fun _ => by omega,fun i => ⟨(d-i).toNat,by omega⟩⟩



/-- Repeating this trace at a later epoch and a displacement
strictly left of the right causal ray forces a periodic exterior.
There is no lower bound on the displacement. -/
theorem recurrence (g : Walk w) (s t : Nat) (b : Int) (l : b+↑s<↑t)
    (pairs : ∀m,run x (s+m) (w m)=run x (t+m) (b+w m) ∧
      run x (s+m) (w m+1)=run x (t+m) (b+w m+1)) : Finite x := by
  let k := (↑t-b-↑s).toNat
  let q := (w 0).natAbs+t+b.natAbs
  have h (i : Int) (z : i≤ -1-↑q) : right x t i=right x s (i+↑k) := by
    rw [right,right,recover g s t b pairs _ (by unfold q at z;unfold k;omega),
      show b+(i+↑k+↑s)=i+↑t by unfold k;omega]
  have det : Determined x (-1-↑q) (2*t+2*s+k) := by
    intro i hi j hj a
    apply cancel (t:=t) (fun m v r => a m v (by omega))
    rw [h i hi,h j hj]
    apply cone
    intro m v
    have e := a (k+m) (by unfold k;omega) (by omega)
    rwa [Int.natCast_add,←Int.add_assoc,←Int.add_assoc] at e
  obtain ⟨a,p,pos,_,r⟩ := det.repeats
  exact ⟨q+a,p,pos,Seam.back (fun i z => r i (by omega))⟩

end Rule30.DoubleRelay.Bobbin.Track.Post.Bell.Clash
