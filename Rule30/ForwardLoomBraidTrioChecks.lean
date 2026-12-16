import Rule30.ForwardLoomBraidTrioTable

/-! Each guard covers 256 continuations. Each three-bit read and
independent control pin covers all 64 relevant continuations. -/
namespace Rule30.ForwardLoom.Braid.Trio
set_option maxHeartbeats 60000000
set_option maxRecDepth 20000

theorem safeRead (m : Mode) (p : Bool) : (readGate m p).Safe := by
  have h : ∀t : Mode,∀v : Bool,guardCheck (command t ^^^ v.toNat)=true := by decide +kernel
  exact ⟨by change 11≤15;decide,by change 22≤22;decide,guarded (h m p)⟩

theorem reads (m : Mode) (p a b c : Bool) : ∀e : Fin 64,
    Relay.test (readGate m p) 11 9 (stored a b c) (live (eval m a b c) p).word e.val=true := by
  have h : ∀t : Mode,∀v i j k : Bool,readCheck (command t ^^^ v.toNat) (stored i j k)
      (live (eval t i j k) v).word=true := by decide +kernel
  exact checked (h m p a b c)
end Rule30.ForwardLoom.Braid.Trio
