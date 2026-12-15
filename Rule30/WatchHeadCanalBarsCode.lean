import Rule30.WatchHeadCanalBarsRhythm

/-! For a fixed number of flags, one finite-interval encoding
works at every scale. Its western background and blank tail
are independent of the input. -/
namespace Rule30.SparseTag.Square.Bars
open Rotor.Front.Pair.Compass.Queue.Flare
open Focus.Path (seed)
open Tide (radius)
open Tide.Beat (encode)
open Pivot (domain inferN)
set_option maxRecDepth 4500

def boundary (n b : Nat) := point n b+Tide.Fixed.rightEdge (extent n b)
def span (n b : Nat) := (boundary n b-site 0).toNat
def install (n b : Nat) (v : Bits) := physical n (read b v) (v.drop (56*b))
def code (b : Nat) := Tide.Beat.stack
  (fun L => span (inferN (L-56*b)) b) (fun L => install (inferN (L-56*b)) b)

private theorem assemble (B : Int) (f : Bits → Row) (w : Bits) (x : Row) (e : f w=x)
    (l : Base x (site 0) 47) (r : ∀i≥B,x i=false) :
    (encode (B-site 0).toNat f).row w=x := by
  funext i
  rw [Encoding.row]
  dsimp only [encode]
  rw [e]
  split
  · rename_i h
    rw [l _ h]
    simp only [Rounds.left,Period.read,List.get_eq_getElem,List.getElem_ofFn,List.length_ofFn]
    exact Rotor.Front.Pair.Compass.Queue.Flare.same (by omega)
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn]
    rw [show site 0+↑(i-site 0).toNat=i by omega]
  rename_i h
  rw [List.length_ofFn] at h
  rw [r _ (by omega)]
  simp [Period.read]

private theorem ageOrigin (q : Rotor.Front.Pair.Compass.Queue.Fast.Clock)
    (r : Int) (h : Focus.origin q r) (e : Nat) : Focus.origin (Focus.age q e) r :=
  ⟨h.1,fun i hi => Focus.blank q r h (q.P*e) i hi⟩

private theorem embedded (L : Nat → Nat) (f : Nat → Bits → Row) (w : Bits) :
    (Tide.Beat.stack L f).row w=(encode (L w.length) (f w.length)).row w := rfl

private theorem blankUpper {x : Row} {b : Int} (p : ∀i≥b,x i=false) (t : Nat) :
    ∀i≥b+↑t,run x t i=false := by
  induction t with
  | zero => exact fun i h => p i (by omega)
  | succ t ih =>
    intro i h
    rw [run,step,ih _ (by omega),ih _ (by omega),ih _ (by omega)]
    rfl

variable (n : Nat) (xs w : Bits)

theorem blank (i : Int) (h : boundary n xs.length≤i) : physical n xs w i=false := by
  let q := inlet n xs w
  have g : Focus.origin (reference n xs) radius := by
    have z : Focus.origin (seed program) radius := Focus.room _
    exact ageOrigin (seed program) radius z _
  have c : q.ref.tap (q.address+1)≤q.ref.d := by
    unfold Rotor.Front.Pair.Compass.Queue.Fast.Clock.tap;omega
  have e : radius-q.shift+↑(shift n xs)≤i := by
    change radius-((reference n xs).tap (tapIndex n xs)-Cable.Duplex.ray (K n xs))+_≤i
    have r : tapIndex n xs<3*deadline (extent n xs.length)+2 := by
      have a := bySize n xs
      unfold indexAt at a
      unfold tapIndex addressAt;omega
    have l := (seed program).decreasing r
    rw [reference,Focus.location]
    have u := absolute n xs
    unfold boundary Tide.Fixed.rightEdge at h
    omega
  have f : Focus.origin q.ref radius := g
  have u := f.1
  refine blankUpper (x:=q.physical) (b:=radius-q.shift) ?_ (shift n xs) i e
  intro j l
  rw [q.upper j (by unfold Cable.Duplex.Inlet.shift at l;omega)]
  exact Focus.blank _ radius f _ _ (by omega)

variable (p : domain n w)
include p

theorem installed : (code xs.length).row (input xs w)=physical n xs w := by
  have v := Pivot.recovery n (Pivot.fitted n p)
  rw [Pivot.fitted n p] at v
  rw [code,embedded,sizeInput n xs w p,extent,Nat.add_sub_cancel_left,v]
  refine assemble (boundary n xs.length) (install n xs.length) _ _ ?_ (armed n xs w).1 (blank n xs w)
  rw [install,(recover xs w).1,(recover xs w).2]

theorem initialized :
    (Tide.Beat.simulation Prefix.alarm).Rel (CTS.initial program (input xs w))
      ((code xs.length).row (input xs w)) := by
  rw [installed n xs w p,←actual n xs w]
  exact (trace n xs w p).initial

end Rule30.SparseTag.Square.Bars
