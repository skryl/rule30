import Rule30.TrackSpoolQuotientDelayTrailKeep

/-!
Even arbitrary changes to every panel cell on every tick after
contact cannot change these first transitions. Each observation
has a complete backwards cone strictly west of the panel. Later
transitions are deliberately outside the conclusion.
-/
namespace Rule30.TrackSpool.Quotient.Delay.Trail
open Order (Word)
open HiddenTile HiddenTile.Relay
open Arithmetic (Unitriangular Transform)
open Ruler (frame)
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

namespace Format
variable (f : Format) {x : Row} {i m : Nat} {w : Word} {z : Nat → Row}

def Driven (x : Row) (z : Nat → Row) :=
  (∀j : Int,j< -(f.panel.width:Int) → z 0 j=x j) ∧
  ∀t (j : Int),j< -(f.panel.width:Int) → z (t+1) j=frame (z t) 1 j

theorem cone (h : f.Driven x z) (t : Nat) (j : Int)
    (q : j+2*↑t< -(f.panel.width:Int)) : z t j=frame x t j := by
  induction t generalizing j with
  | zero => rw [Ruler.origin];exact h.1 _ (by omega)
  | succ t ih =>
    rw [h.2 t j (by omega),HiddenTile.advance,Ruler.origin,HiddenTile.advance,
      ih j (by omega),ih (j+1) (by omega),ih (j+2) (by omega)]

theorem beyond (i m : Nat) (h : m<f.cap i) :
    f.ray i+2*↑(f.date i m)< -(f.panel.width:Int) := by
  have u := (f.clearance i m h).1
  unfold ray date
  unfold Panel.edge at *
  omega

theorem immune (h : m<f.cap i) (q : f.Track x i m w) (e : f.Driven x z)
    (k : Nat) (l : k<w.length) :
    ∃v,v<f.cap (i+k) ∧
    (∀t<f.date (i+k) v,z t (f.ray (i+k))=w[k]) ∧
    z (f.date (i+k) v) (f.ray (i+k))=(!w[k]) := by
  obtain ⟨v,r,_,a,b⟩ := f.indexed h q k l
  have p := f.beyond _ _ r
  exact ⟨v,r,fun t u => (f.cone e _ _ (by omega)).trans (a t u),(f.cone e _ _ p).trans b⟩

theorem guarded (h : m<f.cap i) (q : f.Track x i m w)
    {r s : Nat} (l : r+s≤f.hold) {y : Row}
    (e : ∀j : Int,j< -(f.panel.width:Int) → y j=frame x r j) :
    f.Keeps (frame y s) i w := by
  intro k p
  obtain ⟨v,g,_,_⟩ := f.indexed h q k p
  have a := f.beyond _ _ g
  have b := f.delayed _ _ g
  have t : f.Driven (frame x r) (frame y) := by
    exact ⟨by rw [Ruler.origin];exact e,fun t j _ => by rw [←Ruler.add]⟩
  rw [f.cone t _ _ (by omega),←Ruler.add]
  exact f.visible h _ l q k p

end Format
end Rule30.TrackSpool.Quotient.Delay.Trail
