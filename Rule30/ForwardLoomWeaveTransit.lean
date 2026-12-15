import Rule30.ForwardLoomWeaveCold
import Rule30.ForwardLoomWeaveWeighZero
import Rule30.ForwardLoomWeaveWeighOne
import Rule30.ForwardLoomWeaveTurnZero
import Rule30.ForwardLoomWeaveTurnOne
import Rule30.ForwardLoomWeaveEraseZero
import Rule30.ForwardLoomWeaveEraseOne

/-! Match the six checked transits against the cold field and the
two short pulse words. Every higher continuation is admitted. -/
namespace Rule30.ForwardLoom.Weave
open HiddenTile
open Ruler (frame)
open Block

def start : Block → Bool → Page
  | weigh, false => WeighZero.state0
  | weigh, true => WeighOne.state0
  | turn, false => TurnZero.state0
  | turn, true => TurnOne.state0
  | erase, false => EraseZero.state0
  | erase, true => EraseOne.state0

def finish : Block → Bool → Page
  | weigh, false => WeighZero.state1095
  | weigh, true => WeighOne.state1061
  | turn, false => TurnZero.state980
  | turn, true => TurnOne.state928
  | erase, false => EraseZero.state998
  | erase, true => EraseOne.state972

theorem transit (b : Block) (s : Bool) :
    Path (phase s+skew b) (delay b s) (start b s) (finish b s) := by
  cases b <;> cases s
  · exact WeighZero.certified
  · exact WeighOne.certified
  · exact TurnZero.certified
  · exact TurnOne.certified
  · exact EraseZero.certified
  · exact EraseOne.certified

theorem entry (b : Block) (s : Bool) :
    0<(start b s).count ∧ (start b s).width 0=span b+34 ∧
    (start b s).value 0=2^(span b)*tip s+field b (phase s) := by
  cases b <;> cases s <;> decide +kernel

theorem exit (b : Block) (s : Bool) :
    (finish b s).count=1 ∧ (finish b s).width 0=34 ∧
    (finish b s).value 0=tip (shift b s) := by
  cases b <;> cases s <;> decide +kernel

variable {x : Row} {j : Int} {b : Block} {bs : List Block} {s : Bool}

theorem Hot.enter (h : Hot x j s (b::bs)) :
    Cold x (j-↑(span b)) (phase s+skew b) bs ∧ (start b s).On x (j-↑(span b)) := by
  obtain ⟨c,w⟩ := h
  rw [Cold] at c
  obtain ⟨l,f,g⟩ := entry b s
  refine ⟨c.2,0,l,?_⟩
  rw [f,g]
  exact Pace.join c.1 w (field_step b (phase s)).1

theorem Hot.step (h : Hot x j s (b::bs)) :
    Hot (frame x (delay b s)) (j-↑(span b)) (shift b s) bs := by
  obtain ⟨c,w⟩ := h.enter
  obtain ⟨f,i,u,v⟩ := transit b s w
  obtain ⟨l,a,d⟩ := exit b s
  rw [l] at u
  rw [show i=0 by omega,a,d] at v
  exact ⟨(c.wait f).adjust (align b s),v⟩

theorem Hot.bottom (h : Hot x j s (b::bs)) {t : Nat} (u : t<delay b s) :
    Strip (frame x t) (j-↑(width (b::bs))) 2
      (pair (phase s+offset (b::bs)+t)) := by
  obtain ⟨c,a⟩ := h.enter
  have f := (transit b s a).1
  have v := (c.wait (t:=t) fun r hr => f r (by omega)).last (f t u)
  rw [width,offset,show j-↑(span b+width bs)=j-↑(span b)-↑(width bs) by omega,
    show phase s+(skew b+offset bs)+t=phase s+skew b+t+offset bs by omega]
  exact v

end Rule30.ForwardLoom.Weave
