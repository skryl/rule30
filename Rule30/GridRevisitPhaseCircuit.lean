import Rule30.GridRevisitPhaseControl

/-!
One finite installation, one common pair of exterior periods, and
one fixed 193-cell alarm. The operand list may have any length.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Fold
open HiddenFollow.Phase
open HiddenFollow.Loop.Refire (East)
open HiddenTile.Fir (view view_run)
open HiddenTile.Register (detector)
open Bridge (Arrival)
open Ruler (frame)

def seed (a b c : Bool) := !((a || b) && c)
def port (n : Nat) := Dock.seam (deadline n)+↑(spanN n)
def site (n : Nat) := port n+1737
def background (n : Nat) := Dock.receiver (phase n) (deadline n)
def header (a b c : Bool) (n : Nat) : Row := fun i =>
  if port n≤i then (Bridge.word a b c).testBit (i-port n).toNat else background n i
def row (a b c f : Bool) (u : List Bool) :=
  place (header a b c u.length) (port u.length) 3 (program f u)
def date (n : Nat) := Dock.date (deadline n)
def limit (n : Nat) := HiddenTile.Restart.base
  (HiddenTile.Turn.extent (Dock.size (deadline n)) 78)-4*↑(deadline n)

variable (a b c f : Bool) (u : List Bool)

theorem loaded : East (row a b c f u) (port u.length) (Bridge.word a b c) ∧
    Cold (row a b c f u) (port u.length) 3 (program f u) := by
  refine ⟨fun i => ?_,cold _ _ _ _⟩
  rw [row,untouched _ _ _ _ _ (.inr (by omega)),header,if_pos (by omega),
    show (port u.length+↑i-port u.length).toNat=i by omega]

theorem west (i : Int) (h : i<Dock.seam (deadline u.length)) :
    row a b c f u i=background u.length i := by
  have e := (shape f u).1
  rw [row,untouched _ _ _ _ _ (.inl (by unfold port;omega)),header,
    if_neg (by unfold port;omega)]

set_option exponentiation.threshold 1800 in
theorem exterior : HiddenTile.Restart.Past (row a b c f u) (limit u.length) ∧
    ∀i,site u.length+44≤i → row a b c f u i=false := by
  constructor
  · intro i hi
    have q : i<Dock.seam (deadline u.length) := by
      unfold limit HiddenTile.Restart.base at hi
      unfold Dock.seam Dock.port HiddenTile.Turn.origin HiddenTile.Turn.port HiddenTile.Buffer.center
      omega
    rw [west _ _ _ _ _ _ q]
    exact Dock.finite _ _ i hi
  intro i l
  have e : port u.length≤i := by unfold site at l;omega
  rw [row,untouched _ _ _ _ _ (.inr e),header,if_pos e]
  have d := Nat.mod_eq_of_lt (Bridge.size a b c)
  rw [←d,Nat.testBit_mod_two_pow,decide_eq_false (by unfold site at l;omega),Bool.false_and]

theorem source :
    let x := row a b c f u
    let j := site u.length
    x (j+13)=a ∧ x (j-133)=b ∧ x (j-400)=c ∧
      run x 155 j=(a || b) ∧ run x 375 j=(run x 155 j && c) := by
  have h : East (view (row a b c f u) (site u.length)) (-1737) (Bridge.word a b c) := by
    intro k
    rw [view,show site u.length+(-1737+↑k)=port u.length+↑k by unfold site;omega]
    exact (loaded a b c f u).1 k
  obtain ⟨g,r,w⟩ := HiddenFollow.Loop.Refire.Station.inputs (Bridge.upper h)
  obtain ⟨l,p⟩ := HiddenFollow.Loop.Refire.Station.station (Bridge.upper h)
  simp only [view_run,view,Int.add_zero] at g r w l p
  exact ⟨g,r,w,l,p⟩

theorem launch :
    let e := (a || b) && c
    Arrival (row a b c f u) (port u.length) 3 (Bridge.enter e) (1409+12*e.toNat) :=
  Bridge.verified (loaded a b c f u).1 (Bridge.actual a b c)

theorem arrival :
    Arrival (row a b c f u) (Dock.seam (deadline u.length)) (phase u.length) .low
      (deadline u.length+34*(!(accepts (seed a b c) f u)).toNat) := by
  have h := (launch a b c f u).go (loaded a b c f u).2
  obtain ⟨w,l⟩ := shape f u
  obtain ⟨k,t⟩ := total ((a || b) && c) f u
  rw [w,l,k,t,port,Int.add_sub_cancel,show 3+13*(7+4*u.length)=phase u.length by
    unfold phase;omega] at h
  exact h

theorem fires (s : Nat) :
    detector.fires (run (row a b c f u) s) ↔
      s=date u.length ∧ accepts (seed a b c) f u=true := by
  have h := arrival a b c f u
  rw [Dock.detect (west a b c f u) h.1 h.2.1 (by omega) (align u.length)]
  unfold date
  cases accepts (seed a b c) f u <;> simp

theorem signal :
    detector.eventually (row a b c f u) ↔ accepts (seed a b c) f u=true := by
  constructor
  · rintro ⟨t,h⟩;exact ((fires _ _ _ _ _ t).mp h).2
  exact fun h => ⟨_,(fires _ _ _ _ _ _).mpr ⟨rfl,h⟩⟩

end Rule30.Grid.Revisit.PhaseCounter.Fold
