import Rule30.CompassGrowthCounterTwin

/-!
Only the width metadata is changed. All earlier physical rays,
the last gate and its two reserved control inputs are retained.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Stored.Seal.Twin
open Race (machine beginAt stage mark)

variable (x y : Nat)

def scale := 13+103*(Race.launch x y).delay+(Race.launch x y).depth
def phase := slack x y (scale x y)

theorem room : base x y≤(stage x y).delay := by
  let c := beginAt x y
  have e : Guard.address machine c 0=Compare.index 2 (total c) 0 := by
    rw [Guard.location machine c (by decide),Compare.indexed]
  have p : 2*digits x y+1≤4*(Guard.address machine c 0+1) := by
    rw [e,Compare.index,level]
    change 2*(max x y+1)+1≤4*(max (2*(x+1+(y+1))+4) _+2*0+1)
    omega
  have g : base x y≤Compare.scale (Guard.address machine c 0) :=
    Nat.pow_le_pow_right (by decide) p
  have a := (Compare.range machine c 0).1
  change Compare.scale (Guard.address machine c 0)<Guard.start machine c+1 at a
  have b : Guard.start machine c≤(stage x y).delay := (stage x y).young
  omega

theorem short : phase x y≤(stage x y).delay :=
  Nat.le_trans (Nat.le_of_lt (Nat.mod_lt _ (Nat.two_pow_pos _))) (room x y)

def entry : Board := { stage x y with start := phase x y, young := short x y }
def launch := (entry x y).extend false
def code := encode launch

theorem fitted : (launch x y).delay=(stage x y).delay+1 ∧
    (launch x y).depth=(stage x y).depth+2 := ⟨rfl,rfl⟩

theorem swapped :
    scale x y=scale y x ∧ phase x y=phase y x ∧
    (launch x y).key=(launch y x).key ∧ (launch x y).station=(launch y x).station ∧
    (launch x y).target=(launch y x).target ∧ (launch x y).offset=(launch y x).offset ∧
    (launch x y).arrival=(launch y x).arrival := by
  obtain ⟨a,b⟩ := Race.swapped x y
  have d : (launch x y).delay=(launch y x).delay := congrArg (· + 1) a
  have e : (launch x y).depth=(launch y x).depth := congrArg (· + 2) b
  have q : scale x y=scale y x := by
    change 13+103*(launch x y).delay+(launch x y).depth=
      13+103*(launch y x).delay+(launch y x).depth
    rw [d,e]
  have f : phase x y=phase y x := by rw [phase,phase,q,symmetric]
  have w : (launch x y).key=(launch y x).key :=
    by change scale x y-phase x y=scale y x-phase y x;rw [q,f]
  have j : (launch x y).station=(launch y x).station := by
    rw [Board.station,Board.station,d,w]
  have g : (launch x y).target=(launch y x).target := congrArg Queue.Flare.terminal j
  refine ⟨q,f,w,j,g,?_,?_⟩
  · rw [Board.offset,Board.offset,Board.edge,Board.edge,g,d,e]
  rw [Board.arrival,Board.arrival,d,j]

theorem encoded_pair :
    decode (launch x y).key=(max x y,min x y) := by
  have a : base x y≤scale x y := by
    have h := room x y
    change base x y≤13+103*((stage x y).delay+1)+((stage x y).depth+2)
    omega
  exact recover x y a

theorem prepared_row : code.row (Growth.input x y)=(launch x y).seed :=
  encoded launch x y

theorem decision : (launch x y).result=decide (x≤y) := by
  rw [launch,Board.linked,Bool.false_or,Board.result,show (entry x y).x=(stage x y).x from rfl,
    show (entry x y).delay=(stage x y).delay from rfl,
    show (entry x y).depth=(stage x y).depth from rfl]
  exact Race.decided x y

theorem event : Stop.detector.eventually (launch x y).seed ↔ y<x := by
  rw [(launch x y).exact]
  change (launch x y).result=false ↔ _
  rw [decision]
  simp

theorem first (g : y<x) :
    Stop.detector.fires (run (launch x y).seed (launch x y).arrival) ∧
      ∀ t<(launch x y).arrival, ¬Stop.detector.fires (run (launch x y).seed t) :=
  (launch x y).signal ((decision x y).trans (decide_eq_false (by omega)))

theorem patch :
    (launch x y).near (Race.time x y (mark x y))=Race.patch x y := by
  have a := (entry x y).slice (Race.stamp x y)
  have g := (stage x y).slice (Race.stamp x y)
  rw [Race.exact_patch]
  exact a.trans g.symm

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Stored.Seal.Twin
