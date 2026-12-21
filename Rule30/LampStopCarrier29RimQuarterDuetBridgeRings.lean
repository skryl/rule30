import Rule30.LampStopCarrier29RimQuarterDuetBridgeCycles

/-! A finite strip under a common clock. Compute one
full cycle directly, then reuse the resulting certificate at every
earlier clock epoch up to the first unknown input. -/
namespace Rule30.LampStop.Carrier29.Rim
open RingScan Carry
open Ruler (frame)
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel
open Grid.Revisit.Visit
open Quad.Pulse.Beat.Toggle (trit Shows)
open Quad.Pulse.Beat.Toggle.Meet

set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 110000000
set_option exponentiation.threshold 2048

namespace Adjust.Quarter.Duet.Bridge.Rings

open Rearm (West)
def Strip (x : Row) (n m p : Nat) := Agree (West x n) p.testBit m
def next (q : Carry) (p : Nat) :=
  p ^^^ (p<<<1 ||| p<<<2 ||| (if q=hot then 3 else if q=warm then 1 else 0))

def advance (v : Trace) (p : Nat) := v.foldl (fun a q => next q a) p

variable {x : Row} {n p m t r : Nat} {q : Carry} {v : Trace}

theorem Strip.step (a : Strip x n m p) (h : trit x n 0=q) :
    Strip (frame x 1) n m (next q p) := by
  intro i hi
  change frame x 1 (-↑(n+i:Nat))=(next q p).testBit i
  change ∀j<m,x (-↑(n+j:Nat))=p.testBit j at a
  rw [Quad.Pulse.Beat.Toggle.trit,Ruler.origin] at h
  rw [Three.drift x 0,Ruler.origin,next,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_or,
    Nat.testBit_shiftLeft,Nat.testBit_shiftLeft,a _ hi,←h]
  congr 1
  cases i with
  | zero =>
    rw [show -↑(n+0:Nat)+1=(1-↑n:Int) by omega,show -↑(n+0:Nat)+2=(2-↑n:Int) by omega]
    cases x (1-↑n) <;> cases x (2-↑n) <;> rfl
  | succ i =>
    cases i with
    | zero =>
      rw [show -↑(n+1:Nat)+1= (-↑(n+0:Nat):Int) by omega,
          show -↑(n+1:Nat)+2= (1-↑n:Int) by omega,a 0 (by omega)]
      cases x (1-↑n) <;> cases x (2-↑n) <;>
        simp [Growth.triple, show Nat.testBit 1 1=false by decide, show Nat.testBit 3 1=true by decide]
    | succ i =>
      have z (k : Nat) (l : k≤3) : k.testBit (i+2)=false := by
        apply Nat.testBit_lt_two_pow
        exact Nat.lt_of_lt_of_le (by omega : k<2^2)
          (Nat.pow_le_pow_right (by decide) (by omega))
      rw [show -↑(n+(i+2):Nat)+1= (-↑(n+(i+1):Nat):Int) by omega,
        show -↑(n+(i+2):Nat)+2= (-↑(n+i:Nat):Int) by omega,
        a (i+1) (by omega),a i (by omega),
        z _ (by split <;> first | decide | split <;> decide)]
      simp

theorem Strip.apply (a : Strip x n m p) (h : Shows x n v) :
    Strip (frame x v.length) n m (advance v p) := by
  induction v generalizing x p with
  | nil => rw [List.length_nil,Ruler.origin];exact a
  | cons q v ih =>
    have g : Shows (frame x 1) n v := by
      intro i l
      have z := h (i+1) (by simp;omega)
      rw [List.getElem_cons_succ] at z
      rw [Quad.Pulse.Beat.Toggle.trit,←Ruler.add,Nat.add_comm]
      exact z
    rw [List.length_cons,Nat.add_comm,Ruler.add]
    exact ih (a.step (h 0 (by simp))) g

theorem Strip.repeat (a : Strip x n m p)
    (g : ∀i : Fin m,(advance v p).testBit i.val=p.testBit i.val)
    (h : ∀j<t,Shows (frame x (v.length*j)) n v) :
    Strip (frame x (v.length*t)) n m p := by
  induction t with
  | zero => rwa [Nat.mul_zero,Ruler.origin]
  | succ t ih =>
    have z := (ih (fun j l => h j (by omega))).apply (h t (by omega))
    rw [Nat.mul_succ,Ruler.add]
    exact fun i l => (z i l).trans (g ⟨i,l⟩)

def beat29 := (List.range 29).map Carrier29.clock

theorem Strip.wait (a : Strip x n m p)
    (g : ∀i : Fin m,(advance beat29 p).testBit i.val=p.testBit i.val)
    (h : Arrival x n 0 (29*r)) (l : t≤r) :
    Strip (frame x (29*t)) n m p := by
  have e : beat29.length=29 := by simp [beat29]
  rw [←e]
  apply a.repeat g
  intro j f i k
  rw [e] at k
  rw [Quad.Pulse.Beat.Toggle.trit,←Ruler.add,e]
  have b := h.prior (29*j+i) (by omega)
  rw [clock_congr (show (0+(29*j+i))%29=i%29 by omega)] at b
  simp only [beat29,List.getElem_map,List.getElem_range]
  exact b

end Adjust.Quarter.Duet.Bridge.Rings
end Rule30.LampStop.Carrier29.Rim
