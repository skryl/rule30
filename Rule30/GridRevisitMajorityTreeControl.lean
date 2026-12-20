import Rule30.GridRevisitMajorityTreeSwitch

/-!
A nested lookup on one finite board. The first selected leaf drives the OR and generated carry. Independent interventions are applied only after the unedited orbit reaches the leaf.
-/
namespace Rule30.Grid.Revisit.Majority
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Saturate
open Visit Visit.Quad.Pulse.Beat.Toggle.Meet.Lane Echo
open Three (western)
open Ruler (frame)
set_option maxHeartbeats 7000000
set_option maxRecDepth 9000
set_option Elab.async false

open Twin.Stage
open Field.Pair.Trio
open Field.Pair.Trio.Logic
set_option exponentiation.threshold 2048

namespace Signed

variable {x s : Tape} {w : Tape → Tape} {n i j k : Nat} {b neg a : Bool}

namespace Lookup
variable {p v : List Op} {u : Input} {m c : Nat}
variable {d e : Input}

namespace Station

namespace Tree
variable {α β γ : Nat}

variable {r l y : Program} {f : Wire} {z : Bool}

variable {t : List Nat} {fml : Nat → Program}

variable {path : List Nat}

theorem placed (l : Program) (u : Input) (e : 13*α=13*β+2*γ) (w : α+4≤l.length) (z : Bool)
    (t k : Nat) (r : 2*t≤cut α+k) (q : k≤492) :
    let y := Rec.trial (layout l u β) (moment α γ) 0 z
    Rule30.run y t (↑t-↑k)=
      steps (Edge.press (steps (raw l u) (drift α γ)) (cut α) z) t (cut α+k) := by
  have c : origin l.length β=↑(Script.center (ops l).length)+↑(moment α γ)-↑(cut α) := by
    unfold origin Script.center moment cut Script.port;rw [opLength];omega
  have a : 8+moment α γ=drift α γ+5 := by unfold moment drift;omega
  have s : cut α+k≤Script.port (ops l).length := by unfold cut Script.port;rw [opLength];omega
  have h : Rec.trial (layout l u β) (moment α γ) 0 z=
      HiddenTile.Fir.view (Rec.trial (Script.row (ops l) (supply l u))
        (moment α γ) (origin l.length β) z) (origin l.length β) := by
    funext i
    rw [Rec.trial,layout,HiddenTile.Fir.view_run,HiddenTile.Fir.view,HiddenTile.Fir.view,Rec.trial]
    split <;> split <;> first | rfl | omega
  dsimp only
  rw [h,HiddenTile.Fir.view_run,HiddenTile.Fir.view,c,show
      ↑(Script.center (ops l).length)+↑(moment α γ)-↑(cut α)+(↑t-↑k)=
      (↑(Script.center (ops l).length):Int)+↑(moment α γ)+↑t-↑(cut α+k:Nat) by omega]
  rw [Edge.trialRay _ _ _ _ _ _ _ r s,a,steps_add]
  rfl

theorem control (h : Site l u 0 n α γ) (e : 13*α=13*β+2*γ) (w : α+4≤l.length) (z : Bool) :
    effect (layout l u β) (moment α γ) z (u (n+1)) := by
  obtain ⟨g,s,t⟩ := h.trigger
  have r := Edge.trial (by unfold cut Script.port;omega) g t z
  have q (t k : Nat) (a : 2*t≤318+k) (b : k≤492) :=
    placed l u e w z t k (by unfold cut Script.port;omega) b
  dsimp only [effect]
  rw [show (-78:Int)=↑(168:Nat)-↑(246:Nat) by omega,q 168 246 (by decide) (by decide),
      show (-74:Int)=↑(172:Nat)-↑(246:Nat) by omega,q 172 246 (by decide) (by decide),
      show (-156:Int)=↑(336:Nat)-↑(492:Nat) by omega,q 336 492 (by decide) (by decide),
      show (-152:Int)=↑(340:Nat)-↑(492:Nat) by omega,q 340 492 (by decide) (by decide)]
  exact r

theorem chronology (a : Allowed t path) (b : Allowed t p') :
    date t path<date t p' ↔ offset t path<offset t p' := by
  have l := (timing a).1
  have r := (timing b).1
  unfold date moment
  omega

theorem lookup (t : List Nat) (u : Input) :
    let y:=board t u
    let chosen:=date t (walk u t 0)
    let j:=answer u t 0
    (∀p, Allowed t p → date t p<chosen → passive y (date t p)) ∧
    reply y chosen (u j) (u (j+1)) ∧ ∀z,effect y chosen z (u (j+1)) := by
  obtain ⟨a,i,q⟩ := visits t u 0
  obtain ⟨w,b,_⟩ := timing a
  have s := reaches a u 0 0
  rw [i,q,Nat.zero_div,Nat.zero_add] at s
  rw [←length t 0] at b
  refine ⟨?_,receive s w,control s w b⟩
  intro path x e
  have h := reaches x u 0 0
  rw [Nat.zero_div,Nat.zero_add] at h
  exact pass h (timing x).1 (before x ((chronology x a).mp e))

end Tree
end Station
end Lookup
end Signed

end Rule30.Grid.Revisit.Majority
