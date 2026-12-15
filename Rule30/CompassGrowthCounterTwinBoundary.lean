import Rule30.CompassGrowthCounterTwinSim

/-!
Two independent raw boundaries. Until arming the two input orders
agree throughout the protected lower half-line. At every tick the
width probe is their rightmost disagreement. The output edit lies
strictly below that probe.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Stored.Seal.Twin
open Race (stage)

theorem pivot (t d : Nat) (l : 0<d) :
    Rightmost (Fast.origin t) (Fast.origin (t+d)) (ray d) := by
  refine ⟨Ne.symm (disagrees t d l),?_⟩
  intro i hi
  obtain ⟨n,e⟩ := factor d l
  let j := valuation d
  have f : t+d=(2^j+t)+Compare.period j*n := by
    have v : d=2^j*n*2+2^j := by
      have b : d=2^j*(2*n+1) := e
      rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm 2 n,←Nat.mul_assoc] at b
      exact b
    rw [Compare.period,Nat.pow_succ,Nat.mul_assoc,Nat.mul_comm 2 n,←Nat.mul_assoc]
    omega
  rw [f,Compare.repeated j _ _ (Int.le_of_lt hi)]
  exact ((Guard.toggle t j).2 i hi).symm

variable (x y : Nat)

theorem same_delay : (launch x y).delay=(launch y x).delay := by
  rw [(fitted x y).1,(fitted y x).1,(Race.swapped x y).1]

theorem same_pos (t : Nat) : (launch x y).pos t=(launch y x).pos t := by
  have a := (swapped x y).2.2.2.2.2.1
  have l := (launch x y).position t
  have g := (launch y x).position t
  omega

theorem shared_lower {t : Nat} (l : t≤(launch x y).delay) :
    let b := launch x y
    ∀ i<Stop.left b.station-32*((b.delay:Int)-↑t),
      run (code.row (Growth.input x y)) t i=run (code.row (Growth.input y x)) t i := by
  have a := (launch x y).wall l
  have d := (launch y x).wall (t:=t) (by rw [same_delay];exact l)
  rw [←same_delay x y,←(swapped x y).2.2.2.1] at d
  dsimp only
  intro i hi
  rw [prepared_row,prepared_row,a _ hi,d _ hi]

theorem upper (t : Nat) :
    ∀ i≥-↑(stage x y).depth,
      run (code.row (Growth.input x y)) t (↑((launch x y).pos t)+i)=
        Fast.origin ((stage x y).start+t) i := by
  intro i hi
  have a := (entry x y).inherited false t i hi
  have g : (entry x y).x=Fast.origin (stage x y).start :=
    (Guard.regular Race.machine (Race.beginAt x y)).synced.2
  rw [g,Fast.origin,←Ruler.add] at a
  rw [prepared_row,Board.position]
  exact a

theorem boundary (h : y<x) (t : Nat) :
    Rightmost (run (code.row (Growth.input x y)) t) (run (code.row (Growth.input y x)) t)
      (↑((launch x y).pos t)+ray (x-y)) := by
  let p := (↑((launch x y).pos t):Int)
  have a : -((stage x y).depth:Int)<ray (x-y) := by
    have q := high x y
    rw [Nat.max_eq_left (by omega),Nat.min_eq_right (by omega)] at q
    exact q
  have b : -((stage y x).depth:Int)<ray (x-y) := by
    rw [←(Race.swapped x y).2];exact a
  have e : (stage y x).start+t=(stage x y).start+t+(x-y) := by
    have := difference x y (by omega);omega
  have f := pivot ((stage x y).start+t) (x-y) (by omega)
  rw [←e] at f
  have r := upper y x t
  rw [same_pos y x] at r
  constructor
  · rw [upper x y t _ (Int.le_of_lt a),r _ (Int.le_of_lt b)]
    exact f.1
  intro i hi
  have l : ray (x-y)<i-p := by unfold p;omega
  rw [show i=↑((launch x y).pos t)+(i-p) by unfold p;omega,
    upper x y t _ (by omega),r _ (by omega)]
  exact f.2 _ l

theorem same_length :
    (code.data (Growth.input x y)).length=(code.data (Growth.input y x)).length := by
  have q (m n : Nat) : Growth.operands (Growth.input m n)=(m,n) := by
    simp [Growth.operands,Growth.input,Pulse.parsed,Tally.digits_eq]
  simp only [code,encode,Stop.Wave.assemble,q,List.length_ofFn,(swapped x y).2.2.2.2.2.1]

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Stored.Seal.Twin
