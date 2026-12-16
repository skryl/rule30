import Rule30.DoubleRelayBobbinTrackHeddleHarvestEdit
import Rule30.DoubleRelayBobbinTrackHeddlePaceTagRead

/-! A three-site reader remains synchronized throughout any
replacement. This includes all ten ticks before the next return. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Heddle.Harvest
open Packet
set_option Elab.async false
set_option maxHeartbeats 2000000

open Pace.Tag (off clock enabled)
open Plan.Packed (join)
open Center.Reverse (word short)

set_option maxHeartbeats 5000000 in
private theorem checked : ∀z : Fin 128,∀t : Fin 10,
    let u := evolve (join 1 15 0xd5a z.val) t.val
    (u.testBit (9-t.val) || u.testBit (12-t.val))=false ↔ t.val=0 := by
  decide +kernel

theorem through {x : Row} (h : Hold.Safe x true) (u : Bool) (t : Nat) :
    off (run (service x u) t)=false ↔ (t+1)%11=1 := by
  by_cases c : t<10
  · let z := word (service x u) 5 7
    have q : Has (service x u) (-10+↑(15:Nat)) 7 z := fun _ l => Center.word_bit _ _ l
    have p := ((strip h u).append q).after (m:=13-t) t (by omega)
    have f := checked ⟨z,short ..⟩ ⟨t,c⟩
    dsimp only at f
    rw [p _ (by omega),p _ (by omega),show (-10+↑t+↑(9-t):Int)=-1 by omega,
      show (-10+↑t+↑(12-t):Int)=2 by omega] at f
    exact f.trans (by omega)
  have f := enabled (restart h u) (t-10)
  rw [reopen,←run_add,show 10+(t-10)=t by omega] at f
  exact f.trans (by omega)

variable (east : Row)

theorem synchronized (t : Nat) :
    off (event east t)=false ↔ t%11=1 := by
  by_cases g : t<34
  · rw [early east t g]
    exact enabled (held ..) _
  rw [event,if_neg g]
  have c : Hold.Safe (run (origin east) 33) true := (held east false false).cycle 3
  exact (through c false (t-34)).trans (by omega)

theorem allTicks {x : Nat → Row} (g : ∀t,off (x t)=false ↔ t%11=1)
    (t : Nat) (b : Bool) :
    clock (x t)=some b ↔ ∃n,t=11*n+1 ∧ x (11*n+1) 5=b := by
  constructor
  · intro f
    have l : off (x t)=false := by
      cases e : off (x t) <;> simp_all [clock]
    have p := (g t).mp l
    refine ⟨t/11,by omega,?_⟩
    rw [show 11*(t/11)+1=t by omega]
    simpa only [clock,l,Bool.false_eq_true,if_false,Option.some.injEq] using f
  rintro ⟨n,rfl,f⟩
  rw [clock,(g _).mpr (by omega)]
  exact congrArg some f

theorem ordinary (a b : Bool) (t : Nat) (u : Bool) :
    clock (run (board east a b) t)=some u ↔
      ∃n,t=11*n+1 ∧ run (board east a b) (11*n+1) 5=u :=
  allTicks (enabled (held ..)) t u

theorem changedClock (t : Nat) (u : Bool) :
    clock (event east t)=some u ↔ ∃n,t=11*n+1 ∧ event east (11*n+1) 5=u :=
  allTicks (synchronized east) t u

end Rule30.DoubleRelay.Bobbin.Track.Heddle.Harvest
