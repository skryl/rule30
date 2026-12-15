import Rule30.TwoSixValve

/-!
Five blank invariant slots leave a 17-cell marker head through
the last two doubling columns. The initial packet remains linear
in the binary input length. All later rows support the same gate.
-/
namespace Rule30.Two.Six.Valve
open Ray.Field (Board Calibrated)
open Rotor.Front.Pair.Compass.Bell.Port (Lane)
open Transit.Post (marker)

def pad := List.replicate 5 false
def padded (w : List Bool) := pad++w
def install (w : List Bool) := Rail.install (padded w)

theorem length (w : List Bool) :
    (Rail.Packed.encoder.data (padded w)).length=28+3*w.length := by
  rw [Rail.Packed.identical,Rail.length,padded,List.length_append,pad,List.length_replicate]
  omega

private theorem slot : (Rail.base.write pad).slot.a= -2 := by
  rw [←(Rail.Packed.start.write pad).slot.pos]
  decide +kernel

private theorem fixed : (Rail.base.write pad).x=marker := by
  rw [←(Rail.Packed.start.write pad).exact]
  have a : (Rail.Packed.origin.write pad).a=0 := by decide +kernel
  have b : (Rail.Packed.origin.write pad).bits=2^14 := by decide +kernel
  funext i
  rw [Rail.Packed.Code.row,a,b,marker]
  split
  · exact (decide_eq_false (by omega)).symm
  rw [Nat.testBit_two_pow]
  exact decide_eq_decide.mpr (by omega)

private theorem keeps (c : Lane) (w : List Bool) (i : Int) (g : c.slot.a≤i) :
    ((c.write w).put true).x i=c.x i := by
  cases w with
  | nil => exact c.put_keeps true i g
  | cons b w =>
    have z : (c.put b).a≤i := by change c.slot.a-1≤i;omega
    have y := ((c.put b).write_range w).2
    exact (((c.put b).write w).put_above true i (by omega)).trans
      (((c.put b).write_above w i z).trans (c.put_keeps b i g))

theorem upper (w : List Bool) (i : Int) (l : -2≤i) : (install w).row i=marker i := by
  rw [←fixed]
  have g : (Rail.base.write pad).slot.a≤i := by rw [slot];assumption
  simp only [install,Rail.install,Rail.line,padded,Lane.write_append]
  exact keeps _ _ _ g

theorem head (w : List Bool) : Head (install w) := by
  refine ⟨0,?_⟩
  apply Nat.eq_of_testBit_eq
  intro i
  rw [encoded (show Calibrated (install w) from Rail.calibrated _),upper _ _ (by omega),
    Packet.evolve,show 65536=2^16 from rfl,Nat.testBit_two_pow,marker]
  exact decide_eq_decide.mpr (by omega)

theorem reusable (w : List Bool) (t : Nat) : Head ((install w).after t) :=
  (head w).after (Rail.calibrated _) t

def force (x : Row) (i : Int) (v : Bool) : Row := fun j => if j=i then v else x j

private theorem pin : ∀ d : Fin 6, ∀ x y : Bool, ∀ i : Fin 17,
    (code d.val y).testBit i.val=
      (if i.val=1 then y else (code d.val x).testBit i.val) := by decide +kernel

variable {s : Board} {d : Nat} {x : Bool}

theorem axis (h : Head s) (a : Calibrated s) (g : d<6) (x y : Bool) :
    run (force (arm s d x).row (-1) y) 77 75=zero d y := by
  have u : Calibrated (arm s d x) := a.after _
  have f : Packet.Has (force (arm s d x).row (-1) y) (-2) 155 (code d y) := by
    intro i _
    rw [force]
    by_cases b : i<17
    · have z := pin ⟨d,g⟩ x y ⟨i,b⟩
      change (code d y).testBit i=(if i=1 then y else (code d x).testBit i) at z
      rw [z,←packet h a g x,encoded u]
      simp only [show ((-2:Int)+↑i= -1) ↔ i=1 by omega]
    have v : Calibrated (arm s d y) := a.after _
    rw [←packet h a g y,encoded v,if_neg (by omega),u.empty _ (by omega),
      v.empty _ (by omega)]
  have b := f.after (m:=1) 77 (by decide) 0 (by decide)
  rw [show (-2:Int)+↑(77:Nat)+↑(0:Nat)=75 by decide] at b
  exact b.symm.trans (computed g y)

end Rule30.Two.Six.Valve
