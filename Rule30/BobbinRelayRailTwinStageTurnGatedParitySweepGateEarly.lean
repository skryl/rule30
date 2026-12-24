import Rule30.BobbinRelayRailTwinStageTurnGatedParitySweepGatePatch

/-!
The exact packet, physical repair and first differing control survive the presence of arbitrary data above the mark.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Sweep.Mark.Join.Gate
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

variable {x : Row} {N i j F : Nat}

theorem margin (u : i≤N) (v : j≤N) (c : Bool) (l : 123≤F) :
    let y := change (initial N i j c) F
    ∀t≤endAt (pulses N i j),(t : Int)-1015≤cursor y t := by
  have q : Copies (change (initial N i j c) F)
      (Recovery.initial N i j c) (endAt (pulses N i j)) := by
    intro r b k z
    have h := Bank.close u v c b
    exact (inner (initial N i j c) F r
        (cursor (Recovery.initial N i j c) r+↑k) (by unfold site;omega)).trans
      (copies u v c r b k z)
  dsimp only
  intro t e
  rw [Bank.same q e]
  exact Bank.close u v c e

theorem entry (u : i≤N) (v : j≤N) (c : Bool) (l : 123≤F)
    (h : Through x (change (initial N i j c) F) F) :
    Contrast.Starts x (pulses N i j) c := by
  let y := change (initial N i j c) F
  let r := pulses N i j
  let t := endAt r
  have low (s : Nat) (e : s≤t) : (s : Int)-1015≤cursor y s := margin u v c l s e
  have a : Copies x y t := by
    intro s e k _
    have b := low s e
    exact h s (cursor y s+↑k) (by unfold site;omega)
  have d := Mark.starts u v c l
  have g := transferred a ⟨d.1,d.2.1⟩
  refine ⟨g.1,g.2,?_⟩
  rw [Bank.same a (Nat.le_refl t)]
  apply sameReturn d.2.2
  · unfold Head.waitTicks
    split
    · decide
    split <;> decide
  intro s e
  funext k
  have b := low t (Nat.le_refl _)
  exact h (t+s) (cursor y t+↑k) (by unfold site;omega)

theorem throughSplit {y : Row} {z : Tape} {q t : Nat}
    (h : Through x y F) (l : q≤F) (e : Split (layer y t) z q) :
    Split (layer x t) z q := by
  refine ⟨fun i k => (h.ray t i (by omega)).trans (e.same i k),?_⟩
  rw [h.ray t q l]
  exact e.head

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Sweep.Mark.Join.Gate
