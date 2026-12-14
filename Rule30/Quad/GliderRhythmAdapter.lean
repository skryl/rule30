import Rule30.Quad.GliderRhythmBuffer
import Rule30.Quad.GliderRhythmTapidle
import Rule30.Quad.GliderRhythmTaplive

/-!
An adapter turns either three-bit signal into the same physical
interface accepted by both the remote read and the variable-length
count test. The suffix preparation never sees the value of the bit.
-/
namespace Rule30.Quad.Glider.Rhythm
open Packet Plan.Packed Ruler
open Courier (Below rewind)

def adapter : Nat :=
  0x218f542e718cccef7aaf6b4fe49aa31be7a4bb9dda014c41678e87ea0ced526ac32c2b67044e0e2b48e28e4ea9ced9dbd5fa8e80f0655e15c10a936ef442be8c0fee30b70093c3dfb1afbe1a4c89a16e678019c3b6abe72b621d78359da722f834b2add22baf63eb6d88881479654d56f218b01ad9fc4f0efaa155

def face (b : Bool) := join 1 989 adapter (signal b)

variable {x y : Row} {j : Int} {b : Bool}

theorem adapted (h : Has x j 992 (face b)) :
    Quiet x j 12 737 ∧ Port (frame x 737) j b := by
  cases b with
  | true => exact taplive h
  | false =>
    have a := (tapidle h).1
    refine ⟨fun i hi => a _ (by omega),?_⟩
    intro t ht
    rw [←add,show rail (13+t)=rail (12+(737+t)) by unfold rail;congr 2;omega]
    exact a _ (by omega)

def adapterPrep (j : Int) (y : Row) := rewind (carton (face false) j) y j 737

theorem adapterEnd (g : Below x (adapterPrep j y) (j+989)) (r : Has x (j+989) 3 (signal b)) :
    Port (frame x 737) j b ∧ Below (frame x 737) y j := by
  have raw : Has (adapterPrep j y) j 992 (face false) := cartonWith _ _ _ _ _
  have a : Has x j 989 adapter := by
    have i := raw.replace (m:=989) (by decide) (b:=adapter) (by decide +kernel)
    intro k hk
    rw [g _ (by omega)]
    exact i k hk
  obtain ⟨quiet,p⟩ := adapted (b:=b) (a.append r)
  have e := parallel quiet (adapted raw).1 (g.mono (by omega))
  refine ⟨p,?_⟩
  intro i hi
  exact (e _ hi).trans (Courier.rewind_low _ _ _ _ _ hi)

def bridge (j : Int) (y : Row) := reserve (j-10) (adapterPrep (j-999) y)

theorem send (h : Below x (bridge j y) j) (a : x j=b) (c : x (j+1)=true) :
    Port (frame x 744) (j-999) b ∧ Below (frame x 744) y (j-999) := by
  obtain ⟨s,u⟩ := buffered (j:=j-10) (y:=adapterPrep (j-999) y) (b:=b)
    (by rw [show j-10+10=j by omega];exact h) (by rw [show j-10+10=j by omega];exact a)
    (by rw [show j-10+11=j+1 by omega];exact c)
  rw [show 744=7+737 by decide,add]
  exact adapterEnd (by rw [show j-999+989=j-10 by omega];exact u)
    (by rw [show j-999+989=j-10 by omega];exact s)

end Rule30.Quad.Glider.Rhythm
