import Rule30.DoubleRelayPulse

/-! Two successive openings force the complete 39-cell strip west
of the present guard. Each preimage is checked by forward evolution. -/
namespace Rule30.Two.Feedback.Five.Watch.Wire.Pulse
open Rotor.Front Ruler Routing.Op
open OutPort (Digit Armed)
set_option Elab.async false


open Rotor.Front.Pair.Compass.DoubleTape

def raw (d : Digit) (k : Fin 3) :=
  [[254507464982,254507464961,254507449831],
   [254574573846,254574573825,254574558695],
   [254509516936,254509516957,254509562952],
   [254576644315,254576644301,254576662086]][d.val]![k.val]!

def base (d : Digit) (k : Fin 3) := raw d k + 2^40
def model (d : Digit) (k : Fin 3) := Seal.image 39 (base d k)

private theorem guard (d : Digit) (k : Fin 3) : model d k 1=true :=
  by decide +revert +kernel

private theorem fixed (d : Digit) (k : Fin 3) (i : Fin 22) :
    model d k (-22+i.val)=(OutPort.word d).testBit i.val :=
  by decide +revert +kernel

private theorem future (d : Digit) (k : Fin 3) (i : Fin 17) :
    (evolve (base d k) 13).testBit i.val=(tag k).testBit i.val :=
  by decide +revert +kernel

variable {x y : Row} {ds : Tape} {d : Digit} {k : Fin 3}

theorem step (d : Digit) (k : Fin 3) : Fits (OutPort.step (model d k)) (-17) 17 (tag k) := by
  intro i l
  have r := (Seal.image.filled 39 (base d k)).after 13 i
  rw [frame,show -↑(39:Nat)+↑i+↑(13:Nat)= -17+↑i-9 by omega] at r
  exact r.trans (future d k ⟨i,l⟩)

theorem recover (a : Armed x (d::ds) y) (b : Fits (OutPort.tape ds y) (-17) 17 (tag k)) :
    ∀ j : Int,-39≤j → j<0 → x j=model d k j := by
  let z : Row := fun i => if i<0 then x i else model d k i
  have v : Armed z (d::ds) y :=
    ⟨fun i l => (if_pos l).trans (a.base i l),guard d k⟩
  have g (i : Int) (l : -17≤i) (u : i<0) : OutPort.step z i=OutPort.step (model d k) i := by
    have w := (b (i+17).toNat (by omega)).trans ((step d k (i+17).toNat (by omega)).symm)
    rw [show (-17:Int)+↑(i+17).toNat=i by omega] at w
    exact (v.next.1.base i u).trans w
  have r (n : Nat) (l : n≤17) : ∀ j : Int, -22-n≤j → z j=model d k j := by
    induction n with
    | zero =>
      intro j lo
      unfold z
      split
      · have e := (digit a (j+22).toNat (by omega)).trans
          (fixed d k ⟨(j+22).toNat,by omega⟩).symm
        dsimp only at e
        rwa [show (-22:Int)+↑(j+22).toNat=j by omega] at e
      rfl
    | succ n ih =>
      intro j lo
      by_cases late : -22-n≤j
      · exact ih (by omega) _ late
      have e := edge z (model d k) 13 (j+13) (fun i h => ih (by omega) i (by omega))
      have w := g (j+22) (by omega) (by omega)
      rw [OutPort.step,OutPort.step,show j+22-9=j+13 by omega] at w
      rw [w,show j+13-↑(13:Nat)=j by omega] at e
      exact (show ∀ a b c : Bool, (a ^^ a)=(b ^^ c) → b=c by decide) _ _ _ e
  intro j lo hi
  exact (if_pos hi).symm.trans (r 17 (by decide) j (by omega))

end Rule30.Two.Feedback.Five.Watch.Wire.Pulse
