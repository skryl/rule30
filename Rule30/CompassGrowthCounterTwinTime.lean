import Rule30.CompassGrowthCounterTwinLayout

/-!
The rightmost one gives the unordered registers and the elapsed tick.
For distinct registers, one additional raw pivot distinguishes which
register was larger at launch. This pivot lies strictly inside every
tested suffix. Its comparison uses a dyadic period.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Stored.Seal.Twin
open Race (machine beginAt stage mark)
open Clock (Crop)

theorem square (a u : Nat) (h : u≤a) :
    root (143*(a*a)+a+u)=a := by
  apply Tally.found (by omega)
  · rw [decide_eq_true_iff,Nat.add_mul,Nat.mul_add a a 1,Nat.one_mul,Nat.mul_one]
    omega
  intro j hj
  have b := Nat.mul_le_mul (show j+1≤a from hj) (show j+1≤a from hj)
  apply decide_eq_false
  omega

def unpack (r : Nat) :=
  let k := root r
  let p := decode k
  (p.1,p.2,r-143*(k*k)-scale p.1 p.2)

variable (x y : Nat)

theorem summary_core (b : Board) {t a d : Nat} (g : t≤b.delay)
    (u : decode b.key=(a,d)) (r : scale a d=13+103*b.delay+b.depth) :
    unpack (b.pos t)=(a,d,t) := by
  have l : b.start+t≤b.key := by
    have h := b.young
    unfold Board.key
    omega
  have e : root (b.pos t)=b.key := square _ _ l
  have m : b.key+b.start=scale a d := by
    have := b.young
    unfold Board.key
    omega
  rw [unpack,e,u]
  dsimp only
  rw [←m,Board.pos]
  simp only [Nat.add_assoc,Nat.add_sub_cancel_left]
  rw [←Nat.add_assoc,Nat.add_sub_cancel_left]

theorem summary {t : Nat} (g : t≤(launch x y).delay) :
    unpack ((launch x y).pos t)=(max x y,min x y,t) := by
  have a : scale (max x y) (min x y)=scale x y := by
    rcases Nat.le_total x y with e | e
    · rw [Nat.max_eq_right e,Nat.min_eq_left e,(swapped y x).1]
    rw [Nat.max_eq_left e,Nat.min_eq_right e]
  apply summary_core _ g (encoded_pair x y)
  rw [a,(fitted x y).1,(fitted x y).2,scale]
  rw [show (Race.launch x y).delay=(stage x y).delay+1 from rfl,
    show (Race.launch x y).depth=(stage x y).depth+2 from rfl]

def ray (d : Nat) : Int := -↑(Guard.depth (valuation d))

theorem disagrees (t d : Nat) (l : 0<d) :
    Fast.origin (t+d) (ray d)≠Fast.origin t (ray d) := by
  obtain ⟨n,e⟩ := factor d l
  let j := valuation d
  have f : t+d=(2^j+t)+Compare.period j*n := by
    have v : d=2^j*n*2+2^j := by
      have b : d=2^j*(2*n+1) := e
      rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm 2 n,←Nat.mul_assoc] at b
      exact b
    rw [Compare.period,Nat.pow_succ,Nat.mul_assoc,Nat.mul_comm 2 n,←Nat.mul_assoc]
    omega
  change Fast.origin (t+d) (-↑(Guard.depth j))≠_
  rw [f,Compare.repeated j _ _ (Int.le_refl _)]
  exact (Guard.toggle t j).1

theorem difference (h : y≤x) :
    (stage x y).start+(x-y)=(stage y x).start := by
  have a := Compare.anchored machine (beginAt x y)
  have b := Compare.anchored machine (beginAt y x)
  have f : total (beginAt x y)=total (beginAt y x) := Nat.add_comm _ _
  rw [f] at a
  change (stage x y).start+(x+1)=Compare.anchor machine 0 (total (beginAt y x)) at a
  change (stage y x).start+(y+1)=Compare.anchor machine 0 (total (beginAt y x)) at b
  omega

theorem above {j : Nat} :
    -((Compare.extent machine (beginAt x y) j):Int)<ray (max x y-min x y) := by
  let d := max x y-min x y
  have l : valuation d≤d := by
    by_cases g : d=0
    · rw [g,valuation,if_pos (by omega)];exact Nat.le_refl _
    obtain ⟨m,e⟩ := factor d (by omega)
    have w := Nat.mul_le_mul_left (2^valuation d) (by omega : 1≤2*m+1)
    rw [Nat.mul_one,←e] at w
    exact Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self) w
  have g : valuation d<Guard.address machine (beginAt x y) j := by
    rw [Guard.location machine _ (by decide),Compare.indexed,Compare.index,level]
    have a : total (beginAt x y)=x+1+(y+1) := rfl
    unfold d at *
    omega
  have u := Guard.order g
  unfold Compare.extent ray
  unfold d at u
  omega

theorem observed {t : Nat} {s : Crop}
    (a : s.data=run (launch x y).seed t) (g : (launch x y).pos t≤s.radius) :
    ∀ i≥-↑(stage x y).depth,trace s i=Fast.origin ((stage x y).start+t) i := by
  have e : Clock.right s=(launch x y).pos t :=
    measured_right (by rw [a];exact (launch x y).last t) g
  intro i hi
  rw [trace,e,a,Board.position,Fast.origin,Ruler.add]
  have h : Ruler.frame Rule30.Counter.one (stage x y).start=(entry x y).x :=
    (Guard.regular machine (beginAt x y)).synced.2.symm
  rw [h]
  exact (entry x y).inherited false _ _ hi

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Stored.Seal.Twin
