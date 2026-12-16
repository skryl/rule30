import Rule30.WatchHeadCanalDyadContact

/-! The late report on the single-cut 00 run has a real high at
the second data tap. A second single-cell cut tests that very high. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Dyad
open Flare.Retry
open Watched.Control.Motion.Vault (Ray.walk)

theorem before (b q : Bool) (i : Nat) (l : i<266) :
    history false b true q i=run (board false b) i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [history,ih (by omega),run,show block false b true q (i+1)=none by
      unfold block;split
      · rename_i h;simp at h;omega
      split
      · rename_i h;simp at h;omega
      rfl]
    rfl

theorem cutA (b q : Bool) :
    history false b true q 266=
      Flare.Copy.flip (run (board false b) 266) (352+↑b.toNat) := by
  rw [show 266=265+1 by decide,history,before _ _ _ (by decide)]
  cases b <;> rfl

theorem between (t : Nat) :
    history false false true false (266+t)=run (history false false true false 266) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [←Nat.add_assoc,history,ih,run,
      show block false false true false (266+t+1)=none by simp [block];omega]
    rfl

set_option maxRecDepth 8000
set_option maxHeartbeats 4000000
set_option Elab.async false

theorem survives :
    history false false true false 1330 1412=true := by
  have h := Anchor.Duet.still (fuel false false) 266 352
  have v := (Fork.advance h 1064) 358
  rw [show 1330=266+1064 by decide,between,cutA]
  exact v.trans (by decide +kernel)

theorem cutB (a p : Bool) :
    let t := 1330+68*a.toNat
    history a false p true t=
      Flare.Copy.flip (history a false p false t) (1412+69*↑a.toNat) := by
  have same (i : Nat) (l : i<1330+68*a.toNat) :
      history a false p true i=history a false p false i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [history,history,ih (by omega)]
      congr 1
      simp [block,show i+1≠1330+68*a.toNat by omega]
  dsimp only
  cases a
  · rw [show 1330+68*false.toNat=1329+1 by decide,history,same 1329 (by decide)]
    conv => rhs; rw [history]
    cases p <;> rfl
  rw [show 1330+68*true.toNat=1397+1 by decide,history,same 1397 (by decide)]
  conv => rhs; rw [history]
  rfl

theorem removed :
    history false false true true 1330 1412=false := by
  have h : history false false true true 1330=
      Flare.Copy.flip (history false false true false 1330) 1412 := cutB false true
  rw [h,Flare.Copy.flip,if_pos rfl,survives]
  rfl

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Dyad
