import Rule30.LampStopMeterDispatchEdit

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
set_option Elab.async false
set_option maxHeartbeats 15000000

/-!
The output of any returning job is available as a generated bit
during the next transmission. A diagnostic single-cell change reverses
that bit before all further operations, retaining the entire lag.
-/

namespace Field.Machine.Finite.Beacon.Dispatch
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter

variable {L d k m : Nat} {p q : Bits}

def incoming (f : Program L) (k : Nat) : Nat → Registers
  | 0 => compose ⟨true,4⟩ ((f (k+1)).act true)
  | r+1 =>
    let y := incoming f (k+1) r
    compose ⟨y.data,y.pulses+8⟩ ((f (k+1)).act y.data)

theorem entry (f : Program L) (h : Selected p q m) (r : Nat) (l : m=k+1+r) :
    let y := incoming f k r
    Tap.Entry (board f p q) (edge L (k+1)) y.pulses y.data := by
  dsimp only
  induction r generalizing k with
  | zero =>
    rw [Nat.add_zero] at l
    subst m
    intro v
    let D := v+2+edge L (k+1+1)
    have s := segment (f:=f) (g:=labels p q) (n:=v+2) (k:=k+1) rfl
    have t := start h s
    have g := elapsed ((f (k+1)).sound true) (by omega) t
      (instruction (k:=k+1) (by rw [next L (k+1)];omega))
    rw [Job.span,show v+2+edge L (k+1+1)=v+2+152+L+edge L (k+1) by
      rw [next L (k+1)];omega] at g
    exact ⟨_,by omega,by omega,g⟩
  | succ r ih =>
    intro v
    obtain ⟨n,a,b,g⟩ := ih (k:=k+1) (by omega) v
    have s := segment (f:=f) (g:=labels p q) (n:=n) (k:=k+1) rfl
    have z := h.2.2 (k+1) (by omega)
    have y := elapsed (relay _ _ _) b g (packet z s)
    rw [extent] at y
    have t := elapsed ((f (k+1)).sound _) (by omega) y
      (instruction (k:=k+1) (by rw [next L (k+1)];omega))
    rw [Job.span,show n+edge L (k+1+1)=n+152+L+edge L (k+1) by
      rw [next L (k+1)];omega] at t
    exact ⟨_,by omega,by omega,t⟩

theorem causal (f : Program L) (h : Selected p q m) (l : k<m) :
    let y := incoming f k (m-(k+1))
    let z := answerAt f k (y.pulses+8) (!y.data)
    Tap.Effect (board f p q) (edge L (k+1)) y.pulses y.data z.pulses z.data := by
  have a := entry (k:=k) f h (m-(k+1)) (by omega)
  have b : Tap.Installed (board f p q) (edge L (k+1)) (route f p q (k+1)) := by
    refine ⟨by rw [length];rfl,?_⟩
    intro n
    exact dormant (p:=p) (q:=q) (k:=k+1) (fun j r => selected h j (by omega)) rfl
  rw [route] at b
  exact Tap.effect a b (gate (h.2.2 k l)) (consume f p q k _)

def add : Program 800 := fun _ => digit ⟨true,false,.up⟩

theorem add_chain (m : Nat) (b : Bool) :
    follow add m b=⟨b,53*m+(!b).toNat*m⟩ := by
  induction m generalizing b with
  | zero => rfl
  | succ m ih =>
    rw [follow]
    have f : (add m).act b=⟨b,45+(!b).toNat⟩ := by cases b <;> rfl
    rw [f]
    dsimp only
    rw [ih]
    cases b <;> simp <;> omega

theorem change (h : Selected p q m) :
    First (board add p q) (1515+1590*m) true ∧
    run (board add p q) 12 (returnPin 800 m)=false ∧
    Report (diagnostic (board add p q) 12 (returnPin 800 m) true)
      ⟨false,51+54*m⟩ := by
  have a : answerAt add m 4 true=⟨true,49+53*m⟩ := by
    rw [answerAt,onward,add_chain]
    change (⟨true,4+(45+(53*m+0*m))⟩ : Registers)=_
    congr 1
    omega
  have b : answerAt add m 5 false=⟨false,51+54*m⟩ := by
    rw [answerAt,onward,add_chain]
    change (⟨false,5+(46+(53*m+1*m))⟩ : Registers)=_
    congr 1
    omega
  have z := report add h
  dsimp only at z
  rw [a] at z
  refine ⟨?_,?_,?_⟩
  · rw [show 1515+1590*m=due 5 (49+53*m) true-7 by simp [due];omega]
    exact z
  · rw [(generated add p q m).2,h.1,h.2.1]
    rfl
  · rw [←b]
    exact divert add h

end Field.Machine.Finite.Beacon.Dispatch
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
