import Rule30.DoubleRelayBobbinTrackSoloFenceCallPolicy

/-! The two prescribed prelaunch histories and geometry suffice to build all
new wire and readiness cells from a blank field, including the last four. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Solo.Fence.Call
open Rotor.Front.Pair.Compass
open ForwardLoom.Spur (heads)
open Post
set_option Elab.async false
set_option maxHeartbeats 2000000

namespace Policy

variable {s : Job} {p : Stage s} {x y : Row} {u k : Nat}

def Correct (u k : Nat) (x : Row) :=
  ∀d, u<d → d<boundary u k+5 → read u k x d=need u k d

theorem install (x : Row) (u k : Nat) (z : 6<k) :
    Correct u k (Wire.attach u x (control u k (Wire.pins u k x))) := by
  intro d l r
  have a := (filled (port u k z) (u+1) (need u k)
    (Wire.attach u x (fun _ => false)) (2*k-6)).2 d l (by unfold boundary at r;omega)
  rw [iterate (p:=Wire.pins u k x) rfl _ _ (Nat.le_refl _) z] at a
  exact a

theorem unique (z : 6<k) (a : Correct u k x) (b : Correct u k y)
    (q : Keep x y (u+1)) : Keep x y (boundary u k+5) := by
  have all (n : Nat) (l : u<n) (r : n≤boundary u k+5) : Keep x y n := by
    induction n with
    | zero => omega
    | succ n ih =>
      by_cases h : u<n
      · have keep := ih h (by omega)
        intro i m
        by_cases g : 11-↑n<i
        · exact keep i g
        rw [show i=11-↑n by omega]
        exact Classical.byContradiction fun no => (port u k z).diff
          (x:=x) (y:=y) (d:=n) ⟨no,keep⟩
          ((a n h (by omega)).trans (b n h (by omega)).symm)
      rw [show n=u by omega]
      exact q
  exact all _ (by unfold boundary;omega) (Nat.le_refl _)

theorem certified (h : Fits p x) : Correct p.depth p.hops x := by
  have q := room p
  have a : boundary p.depth p.hops=base p := by unfold boundary;omega
  intro d l r
  rw [read,need,a]
  rw [a] at r
  split
  · rename_i t
    have e := (Wire.port p.depth p.hops (by omega)).same
      (h.1.small (show d+1≤base p by omega))
    exact e.symm.trans (p.ready.2 d l (by omega))
  split
  · rename_i t
    rw [t,p.room.2,h.2.1,decide_eq_false (by omega)]
  rw [view_eq]
  exact h.2.2 d (by omega) r

theorem literal (h : Fits p x) (d : Nat) (l : p.depth<d) (r : d<date p) :
    x (11-↑d)=control p.depth p.hops (Wire.pins p.depth p.hops x) (11-↑d) := by
  have z := room p
  have q := unique z.1 (certified h) (install x p.depth p.hops z.1)
    (fun i g => (if_neg (by omega : ¬i<11-↑p.depth)).symm)
  rw [q _ (by unfold boundary;unfold date at r;omega),Wire.attach,if_pos (by omega)]

end Policy

theorem program (s : Job) (n d : Nat) (l : (stage s n).depth<d) (r : d<visit s n) :
    let u := (stage s n).depth
    let k := hops s n
    row s (11-↑d)=Policy.control u k (Wire.pins u k (row s)) (11-↑d) :=
  Policy.literal (window s n) d l r

end Rule30.DoubleRelay.Bobbin.Track.Solo.Fence.Call
