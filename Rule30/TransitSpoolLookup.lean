import Rule30.TransitSpoolMux

/-!
Every command emits an address, selects a literal, and restores both
literals on the very next boundary. The logical spacing is arbitrary
and does not change the two moving receiver rays.
-/
namespace Rule30.Transit.Spool
open Ruler (frame)

variable {k n d i w : Nat} {x y : Row} {p q : Bool}

theorem Record.next {b : Bool} (h : Record x d p q) (m : 2*d+8≤k)
    (a : Effect k x y b) : Record y d p q := by
  intro j l
  rw [a.retain _ (by unfold spot wire;omega) (by unfold spot wire;omega)]
  exact h j l

def storage (d : Nat) (p q : Bool) (j : Nat) :=
  if j<2*d then false else row p q (2*d+7-j)

namespace Table

variable (s : Table k n)

theorem records (room : 2*d+8≤k) (w : Nat) (b p q : Bool) :
    let x := s.seed w true b (storage d p q)
    Clear x d ∧ Record x d p q ∧ x (spot d+1)=p ∧ x (spot d+4)=q := by
  let x := s.seed w true b (storage d p q)
  have mem (j : Int) (l : spot d≤j) (u : j< -2) :
      x j=storage d p q (-3-j).toNat := by
    have f := (s.literal w true b (storage d p q)).2.2 (-3-j).toNat
      (by unfold spot wire at l;omega)
    rwa [show (-3:Int)-↑(-3-j).toNat=j by omega] at f
  have clear : Clear x d := by
    intro j l u
    rw [mem j (by unfold spot;omega) u,storage,if_pos (by unfold wire at l;omega)]
  have a : Record x d p q := by
    intro i l
    rw [mem _ (by omega) (by unfold spot wire;omega),storage,
      if_neg (by unfold spot wire;omega),
      show 2*d+7-(-3-(spot d+↑i)).toNat=i by unfold spot wire;omega]
  exact ⟨clear,a,a 1 (by decide),a 4 (by decide)⟩

theorem lookup (h : s.Ready w 0 x) (u : w<2^n)
    (a : x (-1)=true) (c : Clear x d) (r : Record x d p q)
    (l : 0<d) (m : 256∣d) (room : 2*d+10≤k) (b : i<n) :
    let bit := x (-2) ^^ total w i
    s.tick i+d+5<s.tick (i+1) ∧
    frame x (s.tick i) (-2)=bit ∧
    frame x (s.tick i+d) (wire d)=bit ∧
    Record (frame x (s.tick i+d)) d p q ∧
    frame x (s.tick i+d+5) (spot d)=(if bit then q else p) ∧
    Clear (frame x (s.tick (i+1))) d ∧
    Record (frame x (s.tick (i+1))) d p q := by
  have old := s.chain h (Nat.le_of_lt b) u
  have new := s.chain h (i:=i+1) b u
  have f := c.next (by omega) old
  have g := r.next (by omega) old
  have bit : frame x (s.tick i) (-2)=(x (-2) ^^ total w i) := by
    rw [old.2.1,a,Bool.true_and]
  have result := mux g f (old.1.trans a) m l
  rw [←Ruler.add,←Nat.add_assoc,bit] at result
  have atSite := carried f l
  rw [←Ruler.add,bit] at atSite
  have data := g.ready f m
  rw [←Ruler.add] at data
  have e := s.enough b
  have t := (s.time_step b).1
  exact ⟨by omega,bit,atSite,data,result,c.next (by omega) new,r.next (by omega) new⟩

end Table
end Rule30.Transit.Spool
