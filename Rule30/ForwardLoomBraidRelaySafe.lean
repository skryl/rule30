import Rule30.ForwardLoomBraidRelayGuard

namespace Rule30.ForwardLoom.Braid.Relay

set_option maxHeartbeats 50000000
set_option maxRecDepth 10000

theorem safeRead (m : Mode) : (readGate m).Safe := by
  cases m with
  | nor =>
    have t : ∀a : Fin 32,∀b : Fin 32,ok (readGate .nor) 5 a.val b.val=true :=
      by decide +kernel
    exact ⟨by decide,by decide,fun a b => enough _ _ 5 (t a) b.val⟩
  | either =>
    have t : ∀a : Fin 2,∀b : Fin 128,ok (readGate .either) 7 a.val b.val=true :=
      by decide +kernel
    exact ⟨by decide,by decide,fun a b => enough _ _ 7 (t a) b.val⟩
  | keep =>
    have t : ∀a : Fin 2,∀b : Fin 1,ok (readGate .keep) 0 a.val b.val=true :=
      by decide +kernel
    exact ⟨by decide,by decide,fun a b => enough _ _ 0 (t a) b.val⟩
  | imply =>
    have t : ∀a : Fin 2,∀b : Fin 1,ok (readGate .imply) 0 a.val b.val=true :=
      by decide +kernel
    exact ⟨by decide,by decide,fun a b => enough _ _ 0 (t a) b.val⟩

end Rule30.ForwardLoom.Braid.Relay
