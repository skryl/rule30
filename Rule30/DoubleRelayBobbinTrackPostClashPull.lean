import Rule30.DoubleRelayBobbinTrackPostClashForce
import Rule30.DoubleRelayBobbinTrackPostSeamPeriod

/-! Eventual western periodicity is invariant over finite time in
Rule 30. A quantitative pullback uses left permutivity on a moving
window of width 2t+p. Any pair of adjacent columns recorded from
arbitrary times onward preserves the distinction. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Bell.Clash
open HiddenTile.Birch (Exterior)
open HiddenTile.Fir (view)
open Diagonal.Packets.Spatial
open Diagonal.Packets.Ground (right)
set_option Elab.async false

def Finite (x : Row) := ∃a p,0<p ∧ Exterior x a p
variable {x y : Row} {a p t : Nat} {d e : Int}

theorem pull (h : Exterior (run x t) a p) (l : 0<p) :
    ∃b q,0<q ∧ b+q≤a+p+t+2^(2*t+p) ∧ Exterior x b q := by
  let u := a+p+t
  have shift (i : Int) (z : i≤ -1-↑u) : right x t i=right x t (i+↑p) := by
    rw [right,right,←Seam.whole h (i+↑p+↑t) (by unfold u at z;omega),
      show i+↑p+↑t-↑p=i+↑t by omega]
  have det : Determined x (-1-↑u) (2*t+p) := by
    intro i hi j hj f
    apply cancel (t:=t) (fun k m n => f k m (by omega))
    rw [shift i hi,shift j hj]
    apply cone
    intro k g
    have z := f (p+k) (by omega) (by omega)
    rwa [Int.natCast_add,←Int.add_assoc,←Int.add_assoc] at z
  obtain ⟨b,q,pos,m,r⟩ := det.repeats
  exact ⟨u+b,q,pos,by unfold u;omega,Seam.back (fun i z => r i (by omega))⟩

theorem invariant (x : Row) (t : Nat) : Finite (run x t) ↔ Finite x := by
  constructor
  · rintro ⟨a,p,l,h⟩
    obtain ⟨b,q,pos,_,e⟩ := pull h l
    exact ⟨b,q,pos,e⟩
  rintro ⟨a,p,l,h⟩
  exact ⟨a+t,p,l,Seam.forward h t⟩

theorem tail (g : Finite y) (r : ∀j≤d,x j=y (e-d+j)) : Finite x := by
  obtain ⟨a,p,l,h⟩ := g
  refine ⟨a+e.natAbs+2*d.natAbs,p,l,Seam.back ?_⟩
  intro i b
  rw [r _ (by omega),r _ (by omega),←Int.add_sub_assoc,Seam.whole h _ (by omega)]

/-- No absolute epoch or spatial alignment is needed. -/
theorem relay (g : Finite y) (s t : Nat) (f : ∀m,
    run x (s+m) d=run y (t+m) e ∧ run x (s+m) (d+1)=run y (t+m) (e+1)) : Finite x := by
  apply (invariant x s).mp
  apply tail (d:=d) (e:=e) ((invariant y t).mpr g)
  intro j l
  have c : Pair (run x s) (view (run y t) (e-d)) d (d-j).toNat := by
    intro m _
    rw [HiddenTile.Fir.view_run,view,view,←run_add,←run_add,
      show e-d+d=e by omega,show e-d+(d+1)=e+1 by omega]
    exact f m
  exact previous c j (by omega) l

theorem rightward (g : ∀i>d,x i=y i) (f : ∀m,run x m d=run y m d)
    (n : Nat) (j : Int) (l : d≤j) : run x n j=run y n j := by
  induction n generalizing j with
  | zero =>
    by_cases p : j=d
    · rw [p,f]
    exact g j (by omega)
  | succ n ih =>
    by_cases p : j=d
    · rw [p,f]
    rw [run,run,Rule30.step,Rule30.step,ih _ (by omega),ih j l,ih (j+1) (by omega)]

end Rule30.DoubleRelay.Bobbin.Track.Post.Bell.Clash
