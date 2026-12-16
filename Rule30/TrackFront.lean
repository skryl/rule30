import Rule30.QueueVetoFuseTrackHistoryPath

namespace Rule30.TrackFront
open Rotor.Front.Pair.Compass.Queue.Flare
open QueueVeto.FuseTrack.History (Spot Edge)
set_option maxRecDepth 8192
set_option Elab.async false

/-! A new four-cell certificate for the Flare front. Low values
bound past retreat. Values 16 through 31 guarantee motion to
the west at asymptotic speed one half, with bounded error. -/

private def weights : Nat :=
  0xe0380e0160d6b5ad6b5ac6318c63180842108421ffffffffffef7bdef7bd2108421084294a5294a5318c6318c639c07380070001300000e2789e03895694056b40c6318c6318b5ac0b5ac0a0280a0294ef7bdef7bddef60def60c8f23c8f2300000000002940528005378de378dee739ce739c4201a4201ac6318c6318b06c1b0001a5294a5294ef7acef7b2def70def60c8721c8721108421084218c6318c632789e27884e739ce739c318c6318c639ce739ce7b5ac8b5ac8ffffffffff5741d577bddef7bdef7bce739ce739000000000008421084211785e17a7ee739ce739cd1344d1344294a5294a5318c6318c639ce739ce7ea3a8ea3a8da769da529ce739ce739bdef7bdef70541505400f7bdef7bdee739ce739cd6b5ad6b5a18c7818c782108421084294a5294a5ef7a6ef7a606c1b06c1bca328c8339b82e0b82e0ad6a0ad6a0f7bcbf7bd3e739ce739cd6b5ad6b5a0843808438108421084218c6318c63ef7bdef7bd294a5294a5c9b26c9b2639ce739ce745515455084f93e4f93ee738ae738ad6b5ad681ac6318c6318b02c0b02c00842108421ef7bdef7bddef7bdef7b2109921099294a5294a5318c6318c6f7bdef7bde4211c4211c4e9294e9295615856158b5ad6b5ad6ffffffffffef7bdef7bddef7bdef7b108421084218c6318c632108421084294a5294a5370dc370c6d1f47d1f5ac6318c631800016000160501405000ef7bdef7bd0ed800ef60ce739ce739b86e1b86f71084210842f7bdef7bdee739ce739c294a5294a5318c6318c639c07380070500005280ef7a9ef7a9dab6ad800ace739ce739bdef7bdef70001500015f7bdef7bdee739ce739c18c0318c030100401004294052940500000000003f41d3f41dda368da37b0641906419bdef7bdef7ad6b5ad6b5f7bdef7bdee738de7391d6b5ad6b5ac0b02c030218c6318c6300000000002f41d2f405def7bdef7b380f9380f945d1745d17a82a0a82b5f7bdef7bde

def cost (p : Int) (u v w : Bool) :=
  (weights >>> (40*(p%143).toNat+5*(u.toNat+2*v.toNat+4*w.toNat)))%32

def Allow (a b d : Nat) : Prop :=
  if 16≤a then 16≤b ∧ a+2*d≤b+1 else a+1≤b+d ∨ 16≤b

def Test (p : Int) (a : Nat) (r s t u : Bool) :=
  if r≠bit (p+38) then Allow a (cost (p+38) s t u) 0
  else if s≠bit (p+39) then ∀ v,Allow a (cost (p+39) t u v) 1
  else if t≠bit (p+40) then ∀ v w,Allow a (cost (p+40) u v w) 2
  else if u≠bit (p+41) then ∀ v w x,Allow a (cost (p+41) v w x) 3
  else a≤13 ∧ ∀ j : Fin 10,∀ v w x,Allow a (cost (p+42+↑j.val) v w x) (4+j.val)

def Check (p : Int) (u v w : Bool) :=
  let a := cost p u v w
  let h := !bit p
  (a≤13 ∨ 16≤a ∧ a≤31) ∧ Test p a
    (localRule (bit (p-2)) (bit (p-1)) h)
    (localRule (bit (p-1)) h u)
    (localRule h u v)
    (localRule u v w)

instance (a b d : Nat) : Decidable (Allow a b d) := by unfold Allow;infer_instance
instance (p : Int) (a : Nat) (r s t u : Bool) : Decidable (Test p a r s t u) := by
  unfold Test;infer_instance
instance (p : Int) (u v w : Bool) : Decidable (Check p u v w) := by
  unfold Check;infer_instance

set_option maxHeartbeats 16000000 in
theorem valid : ∀ p : Fin 143,∀ u v w : Bool,Check p.val u v w := by
  decide +kernel

end Rule30.TrackFront
