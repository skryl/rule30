import Rule30.Quad.GliderChoiceRun

/-! An explicit finite program and two literal input bits. Every
seed uses the same blank right tail and period-639354 left tail.
The latter supplies repeating negation, identity, negation. -/
namespace Rule30.Quad.Glider.Choice
open Ruler Packet

def lane (d : Pair) (r : Nat) (k : Int) :=
  if k< -5506 then (tile .send (r+4)).testBit (k+9266).toNat
  else if k< -2753 then (tile data (r+2)).testBit (k+5506).toNat
  else (tile (.mode d) r).testBit (k+2753).toNat

def road (s : Stream) (r : Nat) (k : Int) :=
  let i := (-1-k).toNat/9266
  lane (s i) (r+42*i) (k-site 0 i)

def loop (i : Nat) : Pair := if i%3=1 then (false,true) else (true,false)
def program (w : List Pair) (i : Nat) : Pair := if h:i<w.length then w[i] else loop i
def left (j : Int) := road loop 40 (j+6513)

def base (w : List Pair) (q : Bool) : Row := fun i =>
  if i< -6513 then road (program w) 40 (i+6513)
  else if i< -2753 then (tile .send 2).testBit (i+6513).toNat
  else if i<0 then (Table.table true false).testBit (i+2753).toNat
  else if i<42 then (Table.mark q).testBit i.toNat else false

def seed (w : List Pair) (q a b : Bool) := Table.put (base w q) (-2753) a b

variable {x : Row} {s : Stream} {r u : Nat} {j : Int} {q a b : Bool}

theorem lane_eq (d : Pair) (k : Int) (e : r%46=u%46) : lane d r k=lane d u k := by
  simp only [lane,tile,e,show (r+4)%46=(u+4)%46 by omega,show (r+2)%46=(u+2)%46 by omega]

theorem Tape.of_road (h : ∀ k<j,x k=road s r (k-j)) : Tape x j r s := by
  have e (i : Nat) (k : Int) (hk : -9266≤k) (hu : k<0) :
      x (site j i+k)=lane (s i) (r+42*i) k := by
    rw [h _ (by unfold site;omega),road,
      show (-1-(site j i+k-j)).toNat/9266=i by unfold site;omega,
      show site j i+k-j-site 0 i=k by unfold site;omega]
  intro i
  constructor
  · intro m hm
    change m<2753 at hm
    rw [show site j i-2753+↑m=site j i+(↑m-2753) by omega,e _ _ (by omega) (by omega),lane,
      if_neg (by omega),if_neg (by omega),show (↑m-2753+2753:Int).toNat=m by omega]
  · intro m hm
    change m<2753 at hm
    rw [show site j i-5506+↑m=site j i+(↑m-5506) by omega,e _ _ (by omega) (by omega),lane,
      if_neg (by omega),if_pos (by omega),show (↑m-5506+5506:Int).toNat=m by omega]
  intro m hm
  change m<3760 at hm
  rw [show site j i-9266+↑m=site j i+(↑m-9266) by omega,e _ _ (by omega) (by omega),lane,
    if_pos (by omega),show (↑m-9266+9266:Int).toNat=m by omega]

theorem left_period (j : Int) (h : j< -6513) : left (j-639354)=left j := by
  let i := (-1-(j+6513)).toNat/9266
  have step : (-1-(j-639354+6513)).toNat/9266=i+69 := by unfold i;omega
  rw [left,left,road,road,step,show loop (i+69)=loop i by
    unfold loop;rw [show (i+69)%3=i%3 by omega]]
  rw [show j-639354+6513-site 0 (i+69)=j+6513-site 0 i by unfold site;omega]
  exact lane_eq _ _ (by unfold i;omega)

theorem baseRead (w : List Pair) (q : Bool) : Read (base w q) 0 q true false (program w) := by
  constructor
  · intro i hi
    have e : Table.span q≤42 := by cases q <;> decide
    rw [base,if_neg (by omega),if_neg (by omega),if_neg (by omega),if_pos (by omega),
      show ((0:Int)+↑i).toNat=i by omega]
  · intro i hi
    rw [base,if_neg (by omega),if_neg (by omega),if_pos (by omega),
      show (0-2753+↑i+2753:Int).toNat=i by omega]
  · intro i hi
    change i<3760 at hi
    rw [base,if_neg (by omega),if_pos (by omega),show (0-6513+↑i+6513:Int).toNat=i by omega]
  apply Tape.of_road
  intro k hk
  rw [base,if_pos (by omega),show k-(0-6513)=k+6513 by omega]

theorem initial (w : List Pair) (q a b : Bool) : Read (seed w q a b) 0 q a b (program w) :=
  (baseRead w q).load a b

theorem independent (w : List Pair) (q a b : Bool) :
    seed w q a b (-65)=a ∧ seed w q a b (-18)=b ∧
    ∀ i,i≠ -65 → i≠ -18 → seed w q a b i=base w q i :=
  Table.putBits _ _ _ _

theorem tails (w : List Pair) (q a b : Bool) (i : Int) :
    (i< -6513-9266*↑w.length → seed w q a b i=left i) ∧ (42≤i → seed w q a b i=false) := by
  constructor
  · intro hi
    rw [(independent w q a b).2.2 _ (by omega) (by omega),base,if_pos (by omega),
      left,road,road,program,dif_neg (by omega)]
  intro hi
  rw [(independent w q a b).2.2 _ (by omega) (by omega),base,if_neg (by omega),
    if_neg (by omega),if_neg (by omega),if_neg (by omega)]

theorem launch (w : List Pair) (q a b : Bool) :
    let v := Table.pick a b q
    frame (seed w q a b) 2114 (-2748)=v ∧
    Machine (frame (seed w q a b) (4974+46*v.toNat)) (-6513) (!v) (program w) :=
  ⟨(initial w q a b).write.2.2.2.2,(initial w q a b).advance.2⟩

end Rule30.Quad.Glider.Choice
