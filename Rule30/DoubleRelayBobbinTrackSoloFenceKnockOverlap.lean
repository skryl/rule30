import Rule30.DoubleRelayBobbinTrackSoloFenceKnockLock

/-! A finite repeated western interval would force the pilot to outlast the next announced decision. Only the overlap of p+155 sites is needed. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Solo.Fence.Knock
set_option Elab.async false
set_option maxHeartbeats 2000000

namespace Lock
variable {x y : Row} {m p N : Nat}

/-- Test period p between the inclusive westward depth m and exclusive N.
The compared copy lies another p sites west. -/
def Band (x : Row) (m N p : Nat) := ∀d,m≤d → d<N → x (-↑d)=x (-↑(d+p:Nat))

theorem Band.after (a : Band x m N p) (b : Nat) :
    Band (run x b) (m+b) (N-b) p := by
  intro d l r
  have w : run x b (-↑d)=run (HiddenTile.Fir.view x (-↑p)) b (-↑d) := by
    apply light_cone
    intro i g f
    rw [HiddenTile.Fir.view]
    have e := a (-i).toNat (by omega) (by omega)
    rwa [show -(↑(-i).toNat:Int)=i by omega,
      show -(↑((-i).toNat+p:Nat):Int)= -↑p+i by omega] at e
  rwa [HiddenTile.Fir.view_run,HiddenTile.Fir.view,
    show -(↑p:Int)+ -↑d= -↑(d+p:Nat) by omega] at w

theorem Band.force (a : Band x m N p) (pos : 0<p) (h : Pilot y)
    (st : ∀t<m+p+155,run x t 0=flash t) (d : Nat) (r : d<N) :
    x (-↑d)=y (-↑d) := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    by_cases g : d<m+p+155
    · rw [shape h d]
      exact texture (x:=x) (T:=m+p+145) (fun t l => st t (by omega)) d 0 (by omega)
    have one (i : Nat) : y (-↑(i+155:Nat))=y (-↑i) := by
      rw [shape h,shape h,shift]
    have w := one (d-155)
    rw [show d-155+155=d by omega] at w
    have v := one (d-p-155)
    rw [show d-p-155+155=d-p by omega] at v
    have f := a (d-p) (by omega) (by omega)
    rw [show d-p+p=d by omega] at f
    have e := a (d-p-155) (by omega) (by omega)
    rw [show d-p-155+p=d-155 by omega] at e
    rw [←f,ih _ (by omega) (by omega),v,←ih (d-p-155) (by omega) (by omega),
      e,ih _ (by omega) (by omega),w]

theorem Band.frozen (a : Band x m N p) (pos : 0<p) (h : Pilot y) (b : Nat)
    (st : ∀t<m+b+p+155,run x (b+t) 0=flash t) (t : Nat) (r : b+t<N) :
    run x (b+t) 0=flash t := by
  have matchRow := (a.after b).force pos h (fun t l => by rw [←run_add,st t l])
  have z := clear h matchRow t 0 (by omega)
  rw [Int.natCast_zero,Int.neg_zero,←run_add,h] at z
  exact z

end Lock

end Rule30.DoubleRelay.Bobbin.Track.Solo.Fence.Knock
