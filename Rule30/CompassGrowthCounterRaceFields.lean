import Rule30.CompassGrowthCounterRaceSpan

/-!
Two advancing physical boundaries, with the unused amount retained.
The comparison label can itself be read on three fixed sites.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race
open Queue.Flare (bit)

variable {x y i : Nat} {z : Row} {p l r : Int}

theorem Span.phase (a : Span z p l r) {q : Int} (e : p%143=q%143) : Span z q l r := by
  have u (j : Int) : bit (q+j)=bit (p+j) := Queue.Flare.same (by omega)
  exact ⟨fun g => a.low (g.trans (u _)),fun g => a.high (g.trans (u _)),
    fun j h b => (a.wall j h b).trans (u _).symm⟩

theorem frontY (a : i≤x) (b : i≤y) :
    Span (run (seed x y) (286*i)) 12 (-44-286*↑(x-i:Nat)) (14+143*↑(y-i:Nat)) := by
  have f := exposed (x:=x) (y:=y) (t:=286*i) (by unfold change;omega)
    (by omega) (by unfold right change last head;omega)
  rw [show right x+↑(286*i:Nat)= -44-286*↑(x-i:Nat) by unfold right change;omega,
    show last y (286*i)=14+143*↑(y-i:Nat) by unfold last head;omega] at f
  exact f.phase (by omega)

theorem frontX (a : i≤x) (b : i≤y) :
    Span (run (seed x y) (286*i+26)) 25 (-18-286*↑(x-i:Nat)) (1+143*↑(y-i:Nat)) := by
  have f := exposed (x:=x) (y:=y) (t:=286*i+26) (by unfold change;omega)
    (by omega) (by unfold right change last head;omega)
  rw [show right x+↑(286*i+26:Nat)= -18-286*↑(x-i:Nat) by unfold right change;omega,
    show last y (286*i+26)=1+143*↑(y-i:Nat) by unfold last head;omega] at f
  exact f.phase (by omega)

theorem frontPay (a : i≤x) (b : i<y) :
    Span (run (seed x y) (286*i+55)) 12 (11-286*↑(x-i:Nat)) (143*↑(y-i:Nat)-13) := by
  have f := exposed (x:=x) (y:=y) (t:=286*i+55) (by unfold change;omega)
    (by omega) (by unfold right change last head;omega)
  rw [show right x+↑(286*i+55:Nat)=11-286*↑(x-i:Nat) by unfold right change;omega,
    show last y (286*i+55)=143*↑(y-i:Nat)-13 by unfold last head;omega] at f
  exact f.phase (by omega)

def labelAt (z : Row) : Label :=
  if z 0 then if z 1 then .stop else .testX
  else if z 11 then .refund else .testY

theorem Span.markY (h : Span z 12 l r) (a : l<0) (b : 11<r) : labelAt z=.testY := by
  rw [labelAt,h.wall 0 a (by omega),h.wall 11 (by omega) b]
  rfl

theorem Span.markX (h : Span z 25 l r) (a : l<0) (b : 1<r) : labelAt z=.testX := by
  rw [labelAt,h.wall 0 a (by omega),h.wall 1 (by omega) b]
  rfl

theorem Span.markHalt (h : Span z 25 l 1) (a : l<0) : labelAt z=.stop := by
  have e : z 1=true := (by decide : ∀ a : Bool,a≠bit (25+1) → a=true) _ h.high
  rw [labelAt,h.wall 0 a (by decide),e]
  rfl

theorem marker (h : x<y) : labelAt (run (seed x y) (change x))=.refund := by
  have f (j : Int) (l : j≤17) : run (seed x y) (change x) j=stopRow j := by
    rw [beneath h (Nat.le_refl _) l,(under x).1]
  rw [labelAt,f 0 (by decide),f 11 (by decide)]
  rfl

theorem residual (h : x<y) :
    Span (run (seed x y) (change x)) 12 11 (143*↑(y-x:Nat)-13) := by
  simpa [change] using frontPay (Nat.le_refl _) h

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race
