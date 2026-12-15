import Rule30.DoubleRelayPulseSerial
import Rule30.DoubleRelayWireEdit

/-! The first sample at the new column distinguishes data from the terminal
key. This frees the opening tick for a direct reading of the live gate. -/
namespace Rule30.Two.Feedback.Five.Watch.Wire.Pulse.Serial
open Rotor.Front Ruler Routing.Op
open OutPort (Digit Armed)
set_option Elab.async false


variable {x : Row} {m : Nat} {q : Bool} {ds : Tape} {d : Digit}

theorem first (h : At m x ds q) : wire x (site m ds.length) 1=ds.isEmpty := by
  obtain ⟨k,f,e⟩ := field h.live
  have u := f 5 (by decide)
  have v := f 6 (by decide)
  have w := f 7 (by decide)
  have r : run (view m ds x) 1 (-11)=decide (k=2) := by
    change (view m ds x (-17+↑(5:Nat)) ^^ (view m ds x (-17+↑(6:Nat)) ||
      view m ds x (-17+↑(7:Nat))))=_
    rw [u,v,w]
    exact (show ∀ j : Fin 3, ((tag j).testBit 5 ^^ ((tag j).testBit 6 || (tag j).testBit 7))=
      decide (j=2) by decide) k
  rw [view,focus,show (-11:Int)+site m ds.length=site m ds.length-11 by omega,e] at r
  exact r

structure Bell (z : Signal) (a : Nat) (d : Digit) : Prop where
  yes : chime z a=true
  no : ∀ i<a, chime z i=false
  read : value z a=d

theorem Bell.unique {z : Signal} {a c : Nat} {e : Digit} (h : Bell z a d) (g : Bell z c e) :
    a=c ∧ d=e := by
  rcases Nat.lt_trichotomy a c with l|rfl|l
  · exact absurd h.yes (by rw [g.no a l];decide)
  · exact ⟨rfl,h.read.symm.trans g.read⟩
  exact absurd g.yes (by rw [h.no c l];decide)

theorem bell {z : Signal} {b : Bool} (p : ∀ t, 1≤t → t≤12 → z t=wave d b t) :
    Bell z 6 d := by
  have r := truth d b
  have e (i : Nat) (l : i≤6) : chime z i=chime (wave d b) i := by
    rw [chime,chime,p _ (by omega) (by omega),p _ (by omega) (by omega),
      p _ (by omega) (by omega),p _ (by omega) (by omega)]
  refine ⟨(e 6 (by decide)).trans r.yes,fun i l => (e i (by omega)).trans (r.no i l),?_⟩
  refine Eq.trans ?_ r.read
  simp only [value,p _ (by decide : 1≤6+1) (by decide),p _ (by decide : 1≤6+3) (by decide)]

theorem hear (h : At m x (d::ds) q) :
    Heard (wire x (site m (d::ds).length)) 6 d ds.isEmpty := by
  have a := bell (b:=ds.isEmpty) (d:=d) (fun t _ l => signal h t (by omega))
  refine ⟨a.yes,a.no,a.read,?_⟩
  rw [stop,signal h _ (by decide)]
  exact (truth _ _).endBit

end Rule30.Two.Feedback.Five.Watch.Wire.Pulse.Serial
