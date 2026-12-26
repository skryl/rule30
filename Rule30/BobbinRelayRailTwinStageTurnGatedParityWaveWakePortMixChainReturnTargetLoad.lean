import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnTargetRack

/-!
Seven existing commands prepare an independent target on the physical strip.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

def bitOp (w : Bool) : Bool → Bool := if w then Bool.not else id

def slot (w : Bool) : Plan
  | 0 => bitOp w
  | 1 => id
  | 2 => Bool.not
  | 3 => bitOp w
  | _ => Bool.not

def seven (p : Rack) (w : Bool) :=
  perform (perform (perform (perform (perform (perform (perform p (slot w 0))
    (slot w 1)) (slot w 2)) (slot w 3)) (slot w 4)) (slot w 5)) (slot w 6)

/-- The five initial entries past the accumulator are unconstrained.
    The same command sequence works for both arithmetic outcomes. -/
private theorem table : ∀b w a c e g i,
    seven ⟨home b,⟨a,c,e,g⟩,i⟩ w=loaded b w := by
  decide +kernel

theorem prepare {p : Rack} {b : Bool} (v : p.face=home b) (w : Bool) :
    seven p w=loaded b w := by
  rcases p with ⟨h,⟨a,c,e,g⟩,i⟩
  change h=home b at v
  subst h
  exact table b w a c e g i

variable {x : Row} {o d : Int} {t s m k : Nat} {f : Plan} {r b w : Bool}

theorem fetch (h : Delivers x o d s (code r f) (length m)) (l : k+7≤m)
    (a : block x o d (s+length k)=home b) (q : ∀i<7,f (k+i)=slot w i) :
    cells x o d (s+length (k+7))=loaded b w := by
  have e (i : Nat) (v : i<7) := runOne (k:=k+i) h (by omega)
  rw [e 6 (by decide),e 5 (by decide),e 4 (by decide),e 3 (by decide),
    e 2 (by decide),e 1 (by decide),e 0 (by decide),
    q 6 (by decide),q 5 (by decide),q 4 (by decide),q 3 (by decide),
    q 2 (by decide),q 1 (by decide),q 0 (by decide)]
  exact prepare (p:=cells x o d (s+length k)) a w

theorem pass (b w : Bool) :
    push (loaded b w) (false,false)=loaded (!b) (b ^^ w) := by
  cases b <;> cases w <;> rfl

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target
