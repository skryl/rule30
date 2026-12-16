import Rule30.CanalClimbRelayGuard

namespace Rule30.CanalClimb.Relay
open ForwardLoom.Braid ForwardLoom.Braid.Relay
open Rule30.Plan.Packed (pack pack_lt pack_bit join)
open Packet (Has evolve)

def cut (k : Nat) : Int := -45*↑k-15

variable (p : Program) (d b : Bool) (e : Row)

theorem before (j t : Nat) (i : Int) (h : i+t<site j) :
    run (p.seed d b e) (29*j+t) i =
    run (p.seed false false (fun _ => false)) (29*j+t) i := by
  rw [run_add,run_add]
  apply light_cone
  intro a _ u
  have l : a-site j<0 := by omega
  have r := ((p.runAll d b e j).1 _ l).trans
    ((p.runAll false false (fun _ => false) j).1 _ l).symm
  rw [atTurn,atTurn,view,view,show site j + (a-site j)=a by omega] at r
  exact r

/-- In the moving frame the two inputs to the western half are fixed
by the program through every tick preceding the last readout. -/
theorem seam (k : Nat) (hk : 0<k) (u : Nat) (hu : u<29*k+17) (a : Fin 2) :
    run (p.seed d b e) u (cut k+u+a.val) =
    run (p.seed false false (fun _ => false)) u (cut k+u+a.val) := by
  by_cases h : u<29*k
  · have f := before p d b e (u/29) (u%29) (cut k+u+a.val)
      (by unfold site cut;omega)
    rwa [show 29*(u/29)+u%29=u by omega] at f
  let t : Fin 17 := ⟨u-29*k,by omega⟩
  have z : 29*k+t.val=u := by dsimp [t];omega
  have v : site k-15+t.val+a.val=cut k+u+a.val := by unfold site cut;omega
  have pin : p.pin b k=p.pin false k := by
    cases k with
    | zero => omega
    | succ _ => rfl
  have f := finalPair p k d b e t a
  have g := finalPair p k false false (fun _ => false) t a
  rw [pin,z,v] at f
  rw [z,v] at g
  exact f.trans g.symm

end Rule30.CanalClimb.Relay
