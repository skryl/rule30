import Rule30.DoubleTapeDispatchSeam

/-! A uniform effective exterior for any controller reaching a
prepared zero profile. No bound on the complexity of its earlier
row is needed. The inverse cut fits 31 blocks in one period. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Wave.Dispatch
open Ruler
set_option Elab.async false

def Prepared (x : Row) (a : Int) (r : Nat) (q : Bool) := Launch (frame x (8*r)) a q

def span (r d : Nat) := 18*r+608≤d
def origin (a : Int) (r d : Nat) := a+16*r-8*d-1
def send (x : Row) (a : Int) (r d : Nat) := shift x (origin a r d)
def output (r d : Nat) : Int := 8*d+1-16*r
def reference (d : Nat) := Direction.Cascade.profile (8*d+1)
def left : Row := fun i => Direction.Cascade.key.testBit ((i-1+4304)%4064).toNat

variable {x : Row} {a : Int} {q : Bool} {r d : Nat}

theorem Prepared.moved (h : Prepared x a r q) (d : Nat) :
    Prepared (send x a r d) (output r d) r q := by
  rw [Prepared,send,move,show output r d=a-origin a r d by unfold output origin;omega]
  exact Launch.moved h _

theorem Prepared.lower (h : Prepared x a r q) (d : Nat) :
    ∀ i<Seam.lower (8*d+1) r, send x a r d i=reference d i := by
  have l := Seam.restore r (x:=send x a r d) (a:=output r d) (h.moved d).1
  rw [show output r d+16*r=8*d+1 by unfold output;omega] at l
  exact l

theorem left.period (i : Int) : left (i+4064)=left i := by
  rw [left,left,show (i+4064-1+4304)%4064=(i-1+4304)%4064 by omega]

theorem Prepared.fixed (h : Prepared x a r q) (l : span r (508*d)) :
    ∀ i<0, send x a r (508*d) i=left i := by
  unfold span at l
  intro i hi
  rw [h.lower _ _ (by unfold Seam.lower;omega),reference,Direction.Cascade.profile,
    Direction.Cascade.ether.periodic _ (by omega),left,
    show (i-(8*↑(508*d:Nat)+1)+4304)%4064=(i-1+4304)%4064 by omega]

theorem Prepared.identical (h : Prepared x a r q) (l : span r d) (t : Nat) (hi : t≤8*d) :
    run (send x a r d) t 0=run (reference d) t 0 := by
  by_cases early : t<8*r
  · apply light_cone
    intro i _ _
    exact h.lower _ _ (by unfold Seam.lower;unfold span at l;omega)
  rw [show t=8*r+(t-8*r) by omega,readLater,readLater]
  apply light_cone
  intro i _ _
  have bound : i<output r d := by unfold output;omega
  rw [(h.moved d).1 i bound,reference,march _ _ _ (by unfold output at bound;omega),
    show 8*(d:Int)+1-16*r=output r d by rfl]

theorem Prepared.first (h : Prepared x a r q) (l : span r d) :
    First (send x a r d) 0 (8*d-9) q := by
  have tags (t : Nat) (hi : t+9≤8*d) : tag (send x a r d) 0 t ↔ t+9=8*d := by
    have e : tag (send x a r d) 0 t ↔ tag (reference d) 0 t := by
      unfold tag
      exact forall_congr' fun i => forall_congr' fun lt =>
        iff_of_eq (congrArg (fun b => b=(476:Nat).testBit i) (h.identical l _ (by omega)))
    rw [e,show (0:Int)=station (8*d+1) d by unfold station;omega]
    exact firstTag (j:=8*d+1) (fun _ _ => rfl) d _ hi
  unfold span at l
  refine ⟨(tags _ (by omega)).mpr (by omega),?_,?_⟩
  · intro t hi u
    have := (tags t (by omega)).mp u
    omega
  have f := h.moved d
  rw [show 8*d-9+10=8*r+(8*(d-r)+1) by omega,readLater,
    show 0-↑(8*r:Nat)=station (output r d) (d-r) by unfold station output;omega,
    (Launch.tail f).sample]
  exact f.2.1

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Wave.Dispatch
