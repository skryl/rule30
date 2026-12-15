import Rule30.CompassGrowthCounterRatesInput

/-!
The quiet state has an exact first departure from its periodic
background every eleven ticks. Restore just that cell and the same
stationary detector receives a signal, independently of higher data.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Beacon
open Queue.Flare
open Center (word_bit)
open Center.Reverse (word short)
open Stop (detector)

def edge (n : Nat) := Queue.Flare.gate n+2
def reference (n : Nat) (i : Int) := bit (124+(i-edge n))

structure Marker (z : Row) (n : Nat) : Prop where
  base : Base z (edge n) 124
  one : z (edge n)=false
  two : z (edge n+1)=false
  three : z (edge n+2)=false

structure Armed (z : Row) (n : Nat) : Prop where
  live : Socket z n
  held : z (terminal n)=true

variable {z : Row} {n : Nat}

theorem Armed.quiet (a : Armed z n) : ¬detector.eventually z := by
  rintro ⟨t,h⟩
  exact a.live.silent a.held ⟨t,(Stop.fires _).mp h⟩

private theorem mask (i : Fin 512) (h : (shield 10).testBit i.val=true) :
    i.val.testBit 0=true ∧ i.val.testBit 1=true ∧ i.val.testBit 2=false ∧
      i.val.testBit 3=false ∧ i.val.testBit 4=false := by
  decide +revert +kernel

theorem Armed.recurs (a : Armed z n) {t : Nat} (e : t%11=10) : Marker (run z t) n := by
  have f := a.live.protected a.held t
  rw [e] at f
  have g := mask ⟨word (run z t) (Queue.Flare.gate n) 9,short ..⟩ f.2
  dsimp only at g
  rw [word_bit _ _ (by decide),word_bit _ _ (by decide),word_bit _ _ (by decide),
    word_bit _ _ (by decide),word_bit _ _ (by decide)] at g
  refine ⟨?_,g.2.2.1,?_,?_⟩
  · intro i hi
    by_cases d : i<Queue.Flare.gate n
    · rw [f.1 _ d]
      apply same
      unfold edge
      omega
    rcases show i=Queue.Flare.gate n+↑(0:Nat) ∨ i=Queue.Flare.gate n+↑(1:Nat) by unfold edge at hi;omega with h|h
    · rw [h,g.1,show 124+(Queue.Flare.gate n+↑(0:Nat)-edge n)=122 by unfold edge;omega]
      decide
    rw [h,g.2.1,show 124+(Queue.Flare.gate n+↑(1:Nat)-edge n)=123 by unfold edge;omega]
    decide
  · rw [show edge n+1=Queue.Flare.gate n+↑(3:Nat) by unfold edge;omega]
    exact g.2.2.2.1
  rw [show edge n+2=Queue.Flare.gate n+↑(4:Nat) by unfold edge;omega]
  exact g.2.2.2.2

theorem Marker.discrepancy (u : Marker z n) :
    (∀ i<edge n,z i=reference n i) ∧ z (edge n)≠reference n (edge n) := by
  refine ⟨u.base,?_⟩
  rw [u.one,reference,Int.sub_self];decide

def press (z : Row) (n : Nat) := Growth.replace z (edge n) true

theorem Marker.launch (u : Marker z n) : Wave (press z n) (Queue.Flare.site n) 2 := by
  have v : center (Queue.Flare.site n) 2=edge n := by unfold center Queue.Flare.site edge Queue.Flare.gate;omega
  unfold Wave
  rw [v]
  constructor
  · intro i hi
    rw [press,Growth.replace,if_neg (by omega),u.base i hi]
    rfl
  have g : ∀ i : Fin 32,i.val.testBit 0=true → i.val.testBit 1=false →
      i.val.testBit 2=false → (flight (2%26)).testBit i.val=true := by decide +kernel
  apply g ⟨word (press z n) (edge n) 5,short ..⟩
  · rw [word_bit _ _ (by decide)];simp [press,Growth.replace]
  · rw [word_bit _ _ (by decide),Int.natCast_one,press,Growth.replace,if_neg (by omega),u.two]
  rw [word_bit _ _ (by decide),press,Growth.replace,if_neg (by omega)]
  exact u.three

theorem Marker.signal (u : Marker z n) :
    detector.fires (run (press z n) (26*n+16)) ∧
      ∀ t<26*n+16, ¬detector.fires (run (press z n) t) := by
  have g := u.launch.signal (by unfold flightTime;omega)
  rw [show flightTime n-2=26*n+16 by unfold flightTime;omega] at g
  exact ⟨(Stop.fires _).mpr g.1,fun t h r => g.2 t h ((Stop.fires _).mp r)⟩

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Beacon
