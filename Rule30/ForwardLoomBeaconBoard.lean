import Rule30.ForwardLoomBeaconAdvance

/-! Two finite words above the period-533 background. All six
endpoint calculations include the whole intervening region
between that background and the recovered destination. -/
namespace Rule30.ForwardLoom.Beacon
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry
open Canal (lay)
open HiddenTile.Fir (view)
open Watched.Control.Seven.Edge.Sound.Port (West)

set_option exponentiation.threshold 1000
set_option maxRecDepth 4000

def seed (v : Bool) := if v then 0x6d2976708791790530fb837e19e380950e13a0b37dc50e609392759d8f96bd6eb29634c72449e60494cf40bc9f95bf76bc9cdfda5051ebd33697ab6e9a3184e8746ec367964b51329c
  else 0x6cf2c969684ddd194dbdee68e07a4211d69845f39d2976760e72f789c989cf086f3f6f38ce50e090e6b9ec98fc9d4713f683f2b4de09620f4ba18f9b88bc5968746ec367964b51329c

def board (b : Int) (v : Bool) := lay (b-533) 0 (seed v)

theorem boardWindow (b : Int) (v : Bool) : Window (view (board b v) (b+7)) (some v) := by
  have a : ∀ i : Fin 244, start (some v)≤i.val →
      (seed v).testBit (539+i.val)=(image (some v)).testBit i.val := by
    cases v <;> decide +kernel
  intro i u l
  rw [view,board,show b+7+(0+↑i)=b-533+1+↑(539+i:Nat) by omega,Canal.upper]
  exact a ⟨i,l⟩ u

theorem boardTop (b : Int) (v : Bool) (k : Int) (h : b+50<k) : board b v k=false := by
  obtain ⟨i,rfl⟩ : ∃ i : Nat,k=b-533+1+↑i := ⟨(k-b+532).toNat,by omega⟩
  rw [board,Canal.upper]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le
    (show seed v<2^583 by cases v <;> decide) (Nat.pow_le_pow_right (by decide) (by omega)))

theorem plain (b : Int) : run (board b true) 1=lay (b-533) 1 0xa5ef1399c8fb0f8dd908c5032e34c1f5933cb19d046d93b1fcff94e4d0f285229ef35769fefe3b0ff7716187e0f4811287e7404bd8da285dd2f0a922eb5acf2c96a26538f3f95bdee6 := by
  apply Canal.transfer
  intro g
  have h := g.2
  change lay (b-533) 0 (seed true) (b-533+1)=true at h
  rw [Canal.top] at h
  contradiction

set_option maxHeartbeats 8000000

theorem sender (b : Int) :
    run (board b true) 98=lay (b+82) 5 0x3785082c9808acf08 := by
  rw [board]
  have h := calculate (w:=0x1bc284164c0456784379fb79c67287048735cf64c7e4ea389fb41f95a6f04b107a5d0c7cdc45e2cb43a3761b3cb25a8994e3cfe56f7b9a381e908475a6117ce74a5d9d839cbde2726273c21bcfdbce3394382439ae7)
    (t:=0) (u:=98) (p:=5) (n:=15) (k:=0x3785082c9808acf08)
    (z:=seed true) (by decide +kernel)
    (by decide) (by unfold recovers;decide +kernel) (by decide) (b-533)
  rw [show b-533+↑(41*15:Nat)=b+82 by omega] at h
  exact h

theorem stop (b : Int) :
    run (board b false) 6=lay b 6 0xde10de7b18f19c := by
  rw [board]
  have h := calculate (w:=0x1bc21bcf631e3394382439ae7b263f2751c4fda0fcad37825883d2e863e6e22f165a1d1bb0d9e592d44ca71e7f2b7bdcd1c0f48423ad308be73a52ecec1ce5ef1393139e10de7ede719c)
    (t:=0) (u:=6) (p:=6) (n:=13) (k:=0xde10de7b18f19c)
    (z:=seed false) (by decide +kernel)
    (by decide) (by unfold recovers;decide +kernel) (by decide) (b-533)
  rw [show b-533+↑(41*13:Nat)=b by omega] at h
  exact h

theorem head (b : Int) :
    run (flip (board b true) (b+44)) 98=lay b 7 0xddc121b9f8be23ef2d2809c465102df017ee7 := by
  rw [board]
  rw [show b+44=b-533+1+↑(576:Nat) by omega,Canal.complement]
  have h := calculate (w:=0x1bb824373f17c47de5a501388ca205be02fdcf64c7e4ea389fb41f95a6f04b107a5d0c7cdc45e2cb43a3761b3cb25a8994e3cfe56f7b9a381e908475a6117ce74a5d9d839cbde2726273c21bcfdbce3394382439ae7)
    (t:=0) (u:=98) (p:=7) (n:=13) (k:=0xddc121b9f8be23ef2d2809c465102df017ee7)
    (z:=0x6c2976708791790530fb837e19e380950e13a0b37dc50e609392759d8f96bd6eb29634c72449e60494cf40bc9f95bf76bc9cdfda5051ebd33697ab6e9a3184e8746ec367964b51329c) (by decide +kernel)
    (by decide) (by unfold recovers;decide +kernel) (by decide) (b-533)
  rw [show b-533+↑(41*13:Nat)=b by omega] at h
  exact h

theorem ruleBit (b : Int) :
    run (flip (run (board b true) 1) (b+49)) 97=lay b 7 0xe61a902fef916675c68aa8b7d8a4f83017ee7 := by
  rw [plain]
  rw [show b+49=b-533+1+↑(581:Nat) by omega,Canal.complement]
  have h := calculate (w:=0x1cc35205fdf22cceb8d15516fb149f0602fdcf64c7e4ea389fb41f95a6f04b107a5d0c7cdc45e2cb43a3761b3cb25a8994e3cfe56f7b9a381e908475a6117ce74a5d9d839cbde2726273c21bcfdbce3394382439ae7)
    (t:=1) (u:=97) (p:=7) (n:=13) (k:=0xe61a902fef916675c68aa8b7d8a4f83017ee7)
    (z:=0x85ef1399c8fb0f8dd908c5032e34c1f5933cb19d046d93b1fcff94e4d0f285229ef35769fefe3b0ff7716187e0f4811287e7404bd8da285dd2f0a922eb5acf2c96a26538f3f95bdee6) (by decide +kernel)
    (by decide) (by unfold recovers;decide +kernel) (by decide) (b-533)
  rw [show b-533+↑(41*13:Nat)=b by omega] at h
  exact h

theorem stophead (b : Int) :
    run (flip (board b false) (b+44)) 6=lay b 6 0xdd24de7b18f19c := by
  rw [board]
  rw [show b+44=b-533+1+↑(576:Nat) by omega,Canal.complement]
  have h := calculate (w:=0x1ba49bcf631e3394382439ae7b263f2751c4fda0fcad37825883d2e863e6e22f165a1d1bb0d9e592d44ca71e7f2b7bdcd1c0f48423ad308be73a52ecec1ce5ef1393139e10de7ede719c)
    (t:=0) (u:=6) (p:=6) (n:=13) (k:=0xdd24de7b18f19c)
    (z:=0x6df2c969684ddd194dbdee68e07a4211d69845f39d2976760e72f789c989cf086f3f6f38ce50e090e6b9ec98fc9d4713f683f2b4de09620f4ba18f9b88bc5968746ec367964b51329c) (by decide +kernel)
    (by decide) (by unfold recovers;decide +kernel) (by decide) (b-533)
  rw [show b-533+↑(41*13:Nat)=b by omega] at h
  exact h

theorem switch (b : Int) :
    run (flip (board b false) (b+20)) 6=lay b 6 0xde10de78baf19c := by
  rw [board]
  rw [show b+20=b-533+1+↑(552:Nat) by omega,Canal.complement]
  have h := calculate (w:=0x1bc21bcf175e3394382439ae7b263f2751c4fda0fcad37825883d2e863e6e22f165a1d1bb0d9e592d44ca71e7f2b7bdcd1c0f48423ad308be73a52ecec1ce5ef1393139e10de7ede719c)
    (t:=0) (u:=6) (p:=6) (n:=13) (k:=0xde10de78baf19c)
    (z:=0x6cf2c968684ddd194dbdee68e07a4211d69845f39d2976760e72f789c989cf086f3f6f38ce50e090e6b9ec98fc9d4713f683f2b4de09620f4ba18f9b88bc5968746ec367964b51329c) (by decide +kernel)
    (by decide) (by unfold recovers;decide +kernel) (by decide) (b-533)
  rw [show b-533+↑(41*13:Nat)=b by omega] at h
  exact h

end Rule30.ForwardLoom.Beacon
