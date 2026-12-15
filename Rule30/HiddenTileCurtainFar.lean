import Rule30.HiddenTileCurtainStream

/-!
Far enough west the installation unrolls regardless of the actual
outcome of a comparison. All required light cones lie below both
upper interfaces. This allows us to close periodic tails without
first deciding whether any query reports.
-/
namespace Rule30.HiddenTile.Curtain.Stream
open Ruler (frame)
open Restart (ladder rewind under gap)

variable {x y : Row} {c : Nat → Nat} {j : Int} {d : Nat}

theorem undo (q : Nat) (f : Nat → Bool) (u : Nat) :
    localRule (ladder q f (u+3)).1 (ladder q f (u+2)).1 (ladder q f (u+1)).1=f (u+2) := by
  simp [ladder,Station.prepend,localRule]

theorem interior (low : ∀ i, i<j-↑d → x i=under c j d y i)
    (t u : Nat) (e : t+u=d) (i : Int) (hi : i+2*↑t<j-↑d) :
    frame x t i=rewind c t u (fun k => y (j-↑k-1)) (j-↑d-i-1).toNat := by
  induction t generalizing i u with
  | zero =>
    rw [Ruler.origin,low i (by omega),under,show u=d by omega]
  | succ t ih =>
    rw [HiddenTile.advance,ih (u+1) (by omega) i (by omega),
      ih (u+1) (by omega) (i+1) (by omega),ih (u+1) (by omega) (i+2) (by omega),
      rewind]
    dsimp only
    let z := (j-↑d-i-3).toNat
    rw [show (j-↑d-i-1).toNat=z+2 by unfold z;omega,
      show (j-↑d-(i+1)-1).toNat=z+1 by unfold z;omega,
      show (j-↑d-(i+2)-1).toNat=z by unfold z;omega]
    exact undo _ _ z

theorem localRecovery (low : ∀ i, i<j-↑d → x i=under c j d y i)
    (i : Int) (hi : i+2*↑d<j) : run x d i=y i := by
  have z := interior low d 0 rfl (i-↑d) (by omega)
  rw [frame,Int.sub_add_cancel,rewind] at z
  rwa [show j-↑(j-↑d-(i-↑d)-1).toNat-1=i by omega] at z

theorem recover (s : Program) (i : Int) (h : i+2*↑(delay s)<0) :
    run (material s) (delay s) i=material (next s) i := by
  let t := time (s 0).threshold (s 0).word.length
  let m := extent (next s)
  let p := material (next s)
  have a : ∀ j : Int, j<0-↑t → material s j=under clockPair 0 t (model m p) j := by
    intro j hj
    rw [unfoldRow,load,plant,if_pos (by unfold port;unfold t at hj;omega)]
  have b : ∀ j, j<top m-↑(gap m) → model m p j=under (Restart.pause m) (top m) (gap m) p j := by
    intro j hj
    rw [model,if_pos (show j<Restart.edge m from hj)]
  have hi : 0<top m := by unfold m extent top size;omega
  change i+2*↑(t+gap m)<0 at h
  change run (material s) (t+gap m) i=p i
  rw [run_add]
  exact (light_cone (fun j _ r => localRecovery a j (by omega))).trans
    (localRecovery b i (by omega))

theorem distant (s : Program) (n : Nat) (i : Int) (h : i+2*↑(elapsed s n)<0) :
    run (material s) (elapsed s n) i=material (atQuery s n) i := by
  induction n generalizing s i with
  | zero => rw [zero,elapsed,run]
  | succ n ih =>
    rw [elapsed] at h
    rw [elapsed,run_add,succ]
    exact (light_cone (fun j _ r => recover s j (by omega))).trans
      (ih (next s) i (by omega))

end Rule30.HiddenTile.Curtain.Stream
