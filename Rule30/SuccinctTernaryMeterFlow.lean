import Rule30.SuccinctTernaryMeter

/-!
The real pulse balance is the number of outgoing carries equal to two.
The delay grows with this balance, yet reads remain at known dates.
The next addition uses the complete trit, including when the amount
is nonzero.
-/
namespace Rule30.Succinct.Ternary
open RingScan
open ForwardLoom.Bobbin.Relay
open Rail.Profile.TwentyThree.ArrayBit.Parallel
open Field Field.Pair Field.Pair.Prime
open Rail.Profile.Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open SelectMap
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000

namespace Meter
open Weight (Op)

def flag (c : Fin 3) : Nat := if c=2 then 1 else 0

def hits (s : Stream) : Nat → Nat
  | 0 => 0
  | j+1 => hits s j+flag (incoming s (j+1))

def cost (j : Nat) := 11492*j

theorem neutral (p : Weight.Op) (a : Fin 5) (q : Nat) (e : p.next a=a)
    (l : p.sub a=0) (m : p.cost+p.add a=q) :
    Trio.Panel (pattern a) (pattern a) (tape p.tiles) p.width q := by
  have g := Finger.compose p.code a
  obtain ⟨x,y⟩ := p.timing a
  rw [l,Nat.add_zero,m] at x
  rw [y,e,x,←Op.tiles,Op.span_tiles] at g
  exact g

theorem watch (c : Fin 3) :
    Trio.Panel (pattern (state c)) (pattern (state c)) (tape test) 8912 518 :=
  neutral Op.read (state c) 518 rfl rfl rfl

theorem increment (c : Fin 3) :
    Trio.Panel (pattern (state c)) (pattern (state c)) (tape bump) 12940 (762+flag c) :=
  neutral (Op.inc 1) (state c) _ rfl rfl ((show ∀c : Fin 3,
    (Op.inc 1).cost+(Op.inc 1).add (state c)=762+flag c by decide +kernel) c)

theorem receive (c : Fin 3) (r : Value) :
    Trio.Panel (pattern (state c)) (pattern (state (out c r))) (tape (group r))
      195134 (11492+flag (out c r)) := by
  have b := SelectMap.panel r record (state c)
  rw [(transition _ _).2.1,sizes.2.2.1,sizes.2.2.2] at b
  have e := joinPanels (joinPanels (watch c) b) (increment (out c r))
  rw [show 518+10212+(762+flag (out c r))=11492+flag (out c r) by omega] at e
  exact e

theorem arrival (s : Stream) (j : Nat) :
    Trio.Panel (pattern 2) (pattern (state (incoming s j))) (tape (blocks s j))
      (195134*j) (cost j+hits s j) := by
  induction j with
  | zero => exact Trio.Logic.idle _
  | succ j ih =>
    have b := joinPanels ih (receive (incoming s j) (s j))
    rw [Nat.mul_succ,hits,show cost (j+1)+(hits s j+flag (incoming s (j+1)))=
        cost j+hits s j+(11492+flag (incoming s (j+1))) by unfold cost;omega]
    exact b

theorem digit (s : Stream) (j : Nat) :
    Trio.Panel (pattern 2) (pattern (residue (total (incoming s j) (s j))))
      (tape (fields s j)) (195134*j+98064) (cost j+hits s j+5772) := by
  have b := SelectMap.panel (s j) front (state (incoming s j))
  rw [(transition _ _).1,sizes.1,sizes.2.1] at b
  exact joinPanels (arrival s j) (joinPanels (watch _) b)

end Meter
end Rule30.Succinct.Ternary
