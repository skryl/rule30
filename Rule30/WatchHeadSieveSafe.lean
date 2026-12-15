import Rule30.WatchHeadSieveGuard

/-! The prefix 1111000 on sites 7 through 13 excludes the guarded
detector on every future tick after a return to the stable set. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Sieve
open Watched.Control (clock build Stable)

private def safeAt : Nat → List Nat
  | 0 => Watched.Control.A
  | 1 => [190,446,702,1726,1982,2750,3518,3774,4030,4286,4542,4798,5822,6078,6590,6846,7614,7870,8126]
  | 2 => [130,386,642,1154,1666,2178,2690,3714,4226,4482,4738,5250,5762,6274,6530,6786,7810]
  | 3 => [454,710,1734,2758,3526,3782,4038,4550,4806,5830,6086,6598,6854,7622,7878,8134]
  | 4 => [106,618,1130,1642,2666,3690,4202,4714,5226,5738,6762,7786]
  | 5 => [170,938,1962,2986,3754,4266,5034,5802,6058,6314,7082,7850,8106]
  | 6 => [170,426,682,1194,2218,3498,4266,4522,4778,5290,6314,6570,7338]
  | 7 => [427,683,1195,1707,1963,3499,3755,4011,4523,4779,5291,5803,6059,6571,6827,7595,7851,8107]
  | 8 => [168,680,1192,1704,2216,2728,3752,4008,4264,4776,5288,5800,6056,6312,6824,7848,8104]
  | 9 => [173,429,685,1709,2733,3501,4013,4269,4525,4781,5805,6061,6573,6829,7597,7853,8109]
  | _ => []

private theorem all : ∀ t : Fin 10, ∀ y ∈ safeAt t.val,
    y/64≠15 ∧ (clock t.val=false → y.testBit 0=false) ∧
    ∀ b : Fin 2, Watched.tick (clock t.val) (y+8192*b.val)%8192∈safeAt ((t.val+1)%10) := by
  decide +kernel

private theorem onward {x t : Nat} (h : x%8192∈safeAt (t%10)) :
    x/64%128≠15 ∧ (clock t=false → x.testBit 0=false) ∧
    Watched.tick (clock t) x%8192∈safeAt ((t+1)%10) := by
  obtain ⟨a,b,c⟩ := all ⟨t%10,by omega⟩ _ h
  have d := c ⟨x/8192%2,by omega⟩
  dsimp only at d b
  rw [show clock (t%10)=clock t by simp [clock]] at b d
  rw [show x%8192+8192*(x/8192%2)=x%2^14 by omega,
    show (t%10+1)%10=(t+1)%10 by omega] at d
  exact ⟨by omega,fun e => (Watched.initial x 13 0 (by decide)).trans (b e),
    by rw [((Watched.initial x 14).tick (n:=13) (clock t)).clip];exact d⟩

theorem safe {x : Nat} (h : Stable x) : ¬guarded.eventually (waiting x) := by
  rintro ⟨t,g⟩
  have each (n : Nat) : ∃ z, z%8192∈safeAt (n%10) ∧
      run (waiting x) n=build (Watched.Control.ground n) z := by
    induction n with
    | zero => exact ⟨x,h,rfl⟩
    | succ n ih =>
      obtain ⟨z,a,e⟩ := ih
      obtain ⟨_,b,c⟩ := onward a
      exact ⟨_,c,by rw [run,e,Sentry.step _ _ b]⟩
  obtain ⟨z,a,e⟩ := each t
  have v := (onward a).1
  rw [e,compare] at g
  omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Sieve
