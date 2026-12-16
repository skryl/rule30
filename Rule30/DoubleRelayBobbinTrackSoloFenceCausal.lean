import Rule30.DoubleRelayBobbinTrackSoloFencePlan
import Rule30.DoubleRelayBobbinTrackSoloFenceSource

/-! The full western control is computed from strict-past samples alone at fixed geometry. The launch bit controls the earliest possible response. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Solo.Fence
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock)
open HiddenTile.Ivy.Fifo (Word)
open ForwardLoom.Spur (heads)
open Post
set_option Elab.async false

namespace Wire
variable {x y : Row} {u k d : Nat}

theorem unique (a : Installed u k x) (b : Installed u k y) (z : 0<k)
    (e : Keep x y (u+1)) : Keep x y (u+2*k+2) := by
  have step (d : Nat) (l : u<d) (r : d<u+2*k+2) (f : Keep x y d) : Keep x y (d+1) := by
    intro i h
    by_cases m : 11-↑d<i
    · exact f _ m
    have q : i=11-↑d := by omega
    rw [q]
    apply Classical.byContradiction
    intro no
    exact (port u k z).diff (x:=x) (y:=y) (d:=d) ⟨no,f⟩ ((a _ l r).trans (b _ l r).symm)
  have all (j : Nat) (l : u<j) (r : j≤u+2*k+2) : Keep x y j := by
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases m : u<j
      · exact step _ m (by omega) (ih m (by omega))
      rw [show j=u by omega]
      exact e
  exact all _ (by omega) (by omega)

/-- Every initial site of the entire fresh interval is determined
by strict-past boundary values and geometry. -/
theorem Installed.literal (a : Installed u k x) (z : 0<k)
    (d : Nat) (l : u<d) (r : d≤u+2*k+1) :
    x (11-↑d)=control u k (pins u k x) (11-↑d) := by
  have e := Wire.load (x:=x) (u:=u) (k:=k) rfl z
  have k := unique a e z (fun i h => (if_neg (by omega : ¬i<11-↑u)).symm)
  rw [k _ (by omega),attach,if_pos (by omega)]

end Wire

namespace Job
variable (s : Job) (n : Nat)

/-- The strict-past compiler produces the exact control on the
infinite row, including the two last cells of each flight. -/
theorem literal (d : Nat) (l : (s.stage n).depth<d) (r : d≤s.receipt n+1) :
    let u := (s.stage n).depth
    let k := s.hops n
    s.row (11-↑d)=Wire.control u k (Wire.pins u k s.row) (11-↑d) := by
  have q := (s.stage n).room
  unfold receipt at r
  rw [(s.stage n).release] at r
  exact (s.window n).2.literal (by omega) d l r

theorem noAdvance (b : Bool) {j : Nat} (l : j<s.hops n) :
    run (Wire.set (run s.row (s.tick n)) (11+↑(s.hops n)) b) j 11=
      run s.row (s.tick n+j) 11 := by
  rw [Wire.earlier _ _ _ _ _ (by omega),run_add]

theorem voltage (b : Bool) :
    run (Wire.set (run s.row (s.tick n)) (11+↑(s.hops n)) b) (s.hops n) 11=(!b) :=
  (s.window n).loaded.output b

theorem earliest (b : Bool) {j : Nat} (l : j<s.hops n-1) :
    ¬alarm (Wire.set (run s.row (s.tick n)) (11+↑(s.hops n)) b) j := by
  intro p
  let a := Wire.set (run s.row (s.tick n)) (11+↑(s.hops n)) b
  have q := (s.stage n).room
  have g := (s.stage n).margin
  unfold alarm at p
  rw [s.noAdvance n b (by omega : j<s.hops n),
    s.noAdvance n b (by omega : j+1<s.hops n)] at p
  by_cases m : j+2<s.hops n
  · rw [s.noAdvance n b m] at p
    simp only [←Nat.add_assoc] at p
    change alarm s.row (s.tick n+j) at p
    unfold hops at l;unfold tick at p
    exact (s.window n).before (by omega) (by unfold Stage.receipt;omega) p
  have d := (s.window n).2
  have l1 : s.tick n+j=(s.stage n).depth+2*(s.stage n).hops-2 := by
    unfold tick hops at *;omega
  have f := p.1
  rw [l1,d.quiet (by omega) (by omega) (by omega)] at f
  contradiction

end Job

end Rule30.DoubleRelay.Bobbin.Track.Solo.Fence
