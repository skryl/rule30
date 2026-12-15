import Rule30.CompassGrowthCounterLine

/-!
One stationary receiver for the whole line and every counterfactual
continuation. Earlier ticks remain silent for arbitrary upper data.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line
open Queue.Flare (terminal Socket Base)
open Stop (detector fires)

variable {n : Nat} {z : Row} {ps : List Pins}

theorem Ready.socket (h : Ready z n []) : Socket z n := by
  apply Stop.Wave.below (Stop.socket n 0)
  intro i hi
  rw [Nat.add_zero] at hi
  have a : Stop.left n+7=terminal n := rfl
  have f := h (terminal n-i).toNat (by omega)
  rw [point,List.length_nil,Int.natCast_zero,Int.add_zero,
    show terminal n-↑(terminal n-i).toNat=i by omega] at f
  rw [f,tail,Stop.Wave.pad,Stop.seed,Nat.add_zero]
  split
  · rw [if_pos (by omega)]
    congr 1
    omega
  rw [if_neg (by omega)]
  congr 1
  omega

theorem Ready.wall (h : Ready z n ps) {t : Nat} (l : t≤ps.length) :
    let k := (↑ps.length:Int)-↑t
    Base (run z t) (Stop.left n-32*k) (18-71*k) := by
  have e := h.flow.1.socket.1
  rw [show run z ps.length=run (run z t) (ps.length-t) by
    rw [←run_add,Nat.add_sub_of_le l]] at e
  have a := Queue.Flare.Back.past e
  rw [show (↑(ps.length-t:Nat):Int)=↑ps.length-↑t by omega] at a
  exact a

theorem Ready.safe (h : Ready z n ps) (d : 8*ps.length≤n)
    {t : Nat} (l : t≤ps.length) : ¬detector.fires (run z t) := by
  rw [fires]
  apply (h.wall l).quiet
  · unfold Stop.left Queue.Flare.gate
    omega
  unfold Stop.left Queue.Flare.gate
  omega

def arrival (n : Nat) (ps : List Pins) := ps.length+Stop.alarm n

theorem Ready.first (h : Ready z n ps) (d : 8*ps.length≤n)
    (b : eval ps (value z n ps)=false) :
    detector.fires (run z (arrival n ps)) ∧
      ∀ t<arrival n ps, ¬detector.fires (run z t) := by
  have a := h.flow.1.socket.sent (h.flow.2.trans b)
  have f := Queue.Flare.first.shift a (fun t ht g =>
    h.safe d (Nat.le_of_lt ht) ((fires _).mpr g))
  exact ⟨(fires _).mpr f.1,fun t ht g => f.2 t ht ((fires _).mp g)⟩

theorem Ready.quiet (h : Ready z n ps) (d : 8*ps.length≤n)
    (b : eval ps (value z n ps)=true) : ¬detector.eventually z := by
  rintro ⟨t,f⟩
  by_cases u : t≤ps.length
  · exact h.safe d u f
  rw [show t=ps.length+(t-ps.length) by omega,run_add] at f
  exact h.flow.1.socket.silent (h.flow.2.trans b) ⟨_,(fires _).mp f⟩

theorem Ready.event (h : Ready z n ps) (d : 8*ps.length≤n) :
    detector.eventually z ↔ eval ps (value z n ps)=false := by
  cases b : eval ps (value z n ps)
  · exact iff_of_true ⟨_,(h.first d b).1⟩ rfl
  exact iff_of_false (h.quiet d b) (by decide)

theorem Ready.intervene (h : Ready z n ps) (d : 8*ps.length≤n) (v : Bool) :
    let u := Growth.replace z (point n ps) v
    (∀ i,i≠point n ps → u i=z i) ∧ run u ps.length (terminal n)=eval ps v ∧
      (detector.eventually u ↔ eval ps v=false) := by
  have e := h.replace v
  have l : value (Growth.replace z (point n ps) v) n ps=v := by simp [value,Growth.replace]
  dsimp only
  rw [e.flow.2,e.event d,l]
  exact ⟨fun i g => if_neg g,rfl,Iff.rfl⟩

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line
