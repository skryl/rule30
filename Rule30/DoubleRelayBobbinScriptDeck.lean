import Rule30.DoubleRelayBobbinScriptDeckBridge
import Rule30.DoubleRelayBobbinScriptDeckAlphabet

/-! Three-register script machines on Track. One fixed finite table handles every finite read-only tape and every triple of input counters. -/
namespace Rule30.DoubleRelay.Bobbin.Script.Deck
open Track (Kind Controller Ready kind count sweep)
open Weave.Counter (Move Path Safe)
set_option Elab.async false

variable {Q : Type}

theorem simulation (p : Program Q) (bs : List Bool) (s : Config Q)
    (w : List (Cell Q)) (e : Holds bs s w) :
    Safe (controller p) w ∧
    (Halts (Track.step (controller p)) (·=[]) w ↔ Halts (step p bs) (stopped p) s) :=
  transfer (step p bs) (stopped p) (controller p) (Holds bs)
    (fun _ _ h z => done p h z)
    (fun _ _ h g => ⟨_,instruction p h g⟩)
    s w e

theorem correct (p : Program Q) (s : Config Q) :
    Safe (controller p) (input s) ∧
    (Halts (Track.step (controller p)) (·=[]) (input s) ↔
      Halts (step p s.tape) (stopped p) s) :=
  simulation p s.tape s (input s) (loaded s)

end Rule30.DoubleRelay.Bobbin.Script.Deck
