import Rule30.HiddenTileSweepCoat

/-! To recover the prescribed sites far west, an upper clock is
needed for only the first part of an inverse. The final d ticks
cost at most 2d sites without any clock assumptions. -/
namespace Rule30.HiddenTile.Sweep
open Restart (under rewind)
open Ruler (frame)

theorem compose (c : Nat → Nat) (t u d : Nat) (f : Nat → Bool) :
    rewind c t (u+d) f=rewind c t u (rewind c (t+u) d f) := by
  induction u generalizing t with
  | zero => rw [Nat.zero_add,Nat.add_zero,rewind]
  | succ u ih =>
    rw [show u+1+d=u+d+1 by omega,rewind,rewind,ih,
      show t+1+u=t+(u+1) by omega]

def offset (c : Nat → Nat) (u : Nat) := fun i => c (u+i)

theorem shifted (c : Nat → Nat) (t u d : Nat) (f : Nat → Bool) :
    rewind c (u+t) d f=rewind (offset c u) t d f := by
  induction d generalizing t with
  | zero => rfl
  | succ d ih =>
    rw [rewind,rewind,show u+t+1=u+(t+1) by omega,ih]
    rfl

theorem split (c : Nat → Nat) (j : Int) (u d : Nat) (y : Row) :
    under c j (u+d) y=under c (j-↑d) u (under (offset c u) j d y) := by
  funext i
  have e : (fun r : Nat => under (offset c u) j d y (j-↑d-↑r-1))=
      rewind c (0+u) d (fun r => y (j-↑r-1)) := by
    rw [Nat.zero_add,←Nat.add_zero u,shifted]
    funext r
    rw [Nat.add_zero,under,show (j-↑d-(j-↑d-↑r-1)-1).toNat=r by omega]
  rw [under,under,e,compose,show j-↑(u+d)-i-1=j-↑d-↑u-i-1 by omega]

theorem recover {c : Nat → Nat} {x y : Row} {j : Int} {u d : Nat}
    (l : ∀ i, i<j-↑(u+d) → x i=under c j (u+d) y i)
    (h : ∀ r, r<u → Strip (frame x r) (j-↑(u+d)) 2 (c r))
    (i : Int) (hi : i+2*↑d<j) : run x (u+d) i=y i := by
  have a : ∀ k, k<j-↑d-↑u → run x 0 k=
      under c (j-↑d) u (under (offset c u) j d y) k := by
    intro k hk
    rw [run,l _ (by omega),split]
  have g := Restart.realized a (fun r hr => by
    rw [Nat.zero_add,show j-↑d-↑u-↑(0:Nat)=j-↑(u+d) by omega]
    exact h r hr)
  rw [Nat.zero_add] at g
  rw [run_add]
  exact Curtain.Stream.localRecovery g i hi

end Rule30.HiddenTile.Sweep
