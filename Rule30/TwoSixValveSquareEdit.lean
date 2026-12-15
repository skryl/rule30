import Rule30.TwoSixValveSquareResult

/-!
After the one-cell intervention and its Rule 30 flight, the
new row still has its finite support bound and arithmetic head.
Rediscovery agrees through the selected ray, inclusive. Nothing
is assumed about addresses further west.
-/
namespace Rule30.Two.Six.Valve.Square
open Ray.Field (Board Calibrated)
open Ray (Table)
open Track (Machine Line Listen)
open Dual (Encodes)
open Dual.Pulse (index altered)
variable {m : Nat}

structure Edge (x y : Board) (i : Nat) : Prop where
  good : Calibrated y
  headed : Head y
  sites : ∀ k, k≤i → y.tap k=x.tap k
  old : ∀ k, k<i → y.read k=x.read k
  bit : y.read i= !(x.read i)

variable {x y : Board} {k i b : Nat}

theorem same_tap (h : Calibrated x) (g : Calibrated y)
    (f : Rightmost y.row x.row (x.tap i)) (l : k≤i) : y.tap k=x.tap k := by
  have z := Ruler.front f (1*2^k)
  have e := h.rays k
  apply Rightmost.unique (g.rays k)
  have s : x.tap i≤x.tap k := by
    rcases Nat.eq_or_lt_of_le l with rfl|p
    · exact Int.le_refl _
    exact Int.le_of_lt (h.rays.earlier p)
  constructor
  · rcases Nat.eq_or_lt_of_le l with rfl|p
    · exact (show ∀ a b c d : Bool, a≠b → b≠c → d≠c → a≠d by decide)
        _ _ _ _ z.1 e.1 f.1
    have a := h.rays.earlier p
    rw [z.2 _ a,f.2 _ a]
    exact e.1
  intro j p
  rw [z.2 _ (by omega),f.2 _ (by omega)]
  exact e.2 _ p

theorem boundary (h : Calibrated x) (r : Head x) (l : 8≤i)
    (f : Rightmost y.row x.row (x.tap i)) (w : y.width=x.width)
    (a : x.read b=true) (t : ∀ j, j≤x.tap b → y.row j=x.row j) : Edge x y i := by
  have p := Relay.west h r l
  have g : Calibrated y := by
    obtain ⟨u,e⟩ := h.head
    obtain ⟨k,m,v⟩ := h.endAt
    have q : k≤x.tap b := Int.le_of_not_gt (fun z => Bool.noConfusion (a.symm.trans (v.2 _ z)))
    exact ⟨⟨u,fun j d => (f.2 _ (by omega)).trans (e _ d)⟩,
      k,by rw [w];exact m,(t _ q).trans v.1,fun j z => (t _ (by omega)).trans (v.2 j z)⟩
  have u := fun k (m : k≤i) => same_tap h g f m
  refine ⟨g,?_,u,?_,?_⟩
  · obtain ⟨v,q⟩ := r
    refine ⟨v,?_⟩
    rw [←q]
    apply Nat.eq_of_testBit_eq
    intro j
    rw [encoded g,encoded h]
    exact f.2 _ (by omega)
  · intro k d
    rw [Board.read,u k (by omega)]
    exact f.2 _ (h.rays.earlier d)
  rw [Board.read,u i (Nat.le_refl _)]
  exact (show ∀ a b : Bool, a≠b → a= !b by decide) _ _ f.1

def changed (s : Board) (p : Table m) (v : Machine m) (z : Line) (d : Nat) : Board :=
  ⟨altered s p v z d v.port.now,(s.after v.port.now).width⟩

theorem edge {s : Board} {p : Table m} {v : Machine m} {z : Line}
    {d : Nat} {a : Log.Entry m} (h : Calibrated s) (r : Head s)
    (g : Encodes s v a) (l : Listen s v.port z) (u : 8≤index p v)
    (t : 2*d+index p v<v.port.width) :
    Edge (s.after v.port.now) (changed s p v z d) (index p v) := by
  have y := l.1.taps h (show index p v<v.port.width+3 by omega)
  have b : (s.after v.port.now).read v.port.width=true := by
    obtain ⟨_,q,_⟩ := g.record
    rw [q.index]
    exact first_one q.tape
  apply boundary (y:=changed s p v z d) (h.after _) (r.after h _) u _ rfl b
  · intro j e
    rw [h.stable] at e
    have m := Dual.Pulse.gap h (show index p v≤v.port.width by omega)
    rw [changed]
    dsimp only [altered]
    rw [y]
    apply Dual.Pulse.west
    omega
  rw [h.stable,←y]
  exact Dual.Pulse.east (Nat.sub_le _ d)

end Rule30.Two.Six.Valve.Square
