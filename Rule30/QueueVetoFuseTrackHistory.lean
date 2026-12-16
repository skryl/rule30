import Rule30.QueueVetoFuseTrackPhaseResult

/-! A four-cell certificate for the first disagreement with Flare.
Values 0..13 bound how far this front can have retreated since
initialization. Values 14..17 bound how far the front can advance
in the future. The second region is closed under Rule 30. -/
namespace Rule30.QueueVeto.FuseTrack.History
open Rotor.Front.Pair.Compass.Queue.Flare
set_option maxRecDepth 8192
set_option Elab.async false

private def weights : Nat :=
  0x88220881608c6318c6318c6308c63008421084218c6318c6318c6318c63121084210842c0a52c205340d0340d039c0738007701d1700008a6298822954140542008c6318c631842008420080200802108c6318c631842008420080e0380e030000000000294052800584611846118c6318c63142010420108c6318c631806018000184611846108c62c8c62f8420e842008862188621108421084218c6318c638c6318c6318c6318c631318c6318c63bcef3bdef8c62e8c6288c6318c63154411546318c6318c6318c6318c6310000000000084210842114451145d184611846118120481204294b0294a5318c6318c679de779ce78a2288a2288a6298a5298c6318c6318c6318c63104010040008c6318c6318c6318c6318c6318c63118c7018c7021084210848c6318c6318c6308c63004411044118220880210882208822084200842008c62b8c6308c6318c6318c6318c6310843108431108421084218c6318c638c6318c631842058420581a0681a0639cef39cef745d1745084c5314c5318420a8420a84611844118461184611802008020008421084218c6318c6318c6318c6312109021090294a5294a5340d0342108c6318c63142111421114c5294c529545515455184611846118c6318c6318c6318c6318c6318c631108421084218c6318c6321084210842c4b12c4b1846118461089e2789e318c6318c631000110001104010040008c6318c6310c1800c2008461184611806018061110842108428c6318c6318c6318c6312c0b02c0a5318d0318d03bc0f3bdef0440e046208c6298c62982a0a8000a8c6318c6318c6318c63100010000108c6318c6318c6318c63118c0318c030100401004294052940500010000107c5f17c411822088221104411044118c6318c6318c6308c6308c6318c6318420d8420e846118461180a028020218c6318c6300000000008c6318c6318c6318c631380f1380f1745d17451180200802118c6318c631

def cost (p : Int) (u v w : Bool) :=
  (weights >>> (40*(p%143).toNat+5*(u.toNat+2*v.toNat+4*w.toNat)))%32

def Allow (a b d : Nat) : Prop :=
  if 14≤a then 14≤b ∧ a+d≤b+1 else a+1≤b+d ∨ 14≤b

def Test (p : Int) (a : Nat) (r s t u : Bool) :=
  if r≠bit (p+38) then Allow a (cost (p+38) s t u) 0
  else if s≠bit (p+39) then ∀ v,Allow a (cost (p+39) t u v) 1
  else if t≠bit (p+40) then ∀ v w,Allow a (cost (p+40) u v w) 2
  else if u≠bit (p+41) then ∀ v w x,Allow a (cost (p+41) v w x) 3
  else a<14 ∧ ∀ j : Fin 10,∀ v w x,Allow a (cost (p+42+↑j.val) v w x) (4+j.val)

def Check (p : Int) (u v w : Bool) :=
  let a := cost p u v w
  let h := !bit p
  a≤17 ∧ Test p a
    (localRule (bit (p-2)) (bit (p-1)) h)
    (localRule (bit (p-1)) h u)
    (localRule h u v)
    (localRule u v w)

instance (a b d : Nat) : Decidable (Allow a b d) := by unfold Allow;infer_instance
instance (p : Int) (a : Nat) (r s t u : Bool) : Decidable (Test p a r s t u) := by
  unfold Test;infer_instance
instance (p : Int) (u v w : Bool) : Decidable (Check p u v w) := by
  unfold Check;infer_instance

set_option maxHeartbeats 8000000 in
theorem valid : ∀ p : Fin 143,∀ u v w : Bool,Check p.val u v w := by
  decide +kernel

end Rule30.QueueVeto.FuseTrack.History
