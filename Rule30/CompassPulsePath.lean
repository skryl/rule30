import Rule30.CompassPulseCycle

/-!
A pulse or a pair of zeros reaches a physical digit across any
length of clear space. The second copy handles the odd distances.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Pulse
open Ruler (frame)
open HeadContact (Clear)

def travel (r w : Int) := ((w-r).toNat+1)/2

structure Path (x : Row) (r w : Int) (z : Bool) : Prop where
  order : r<w
  first : x w=z
  second : x (w+1)=z
  gap : ∀ i, r<i → i<w → x i=false

namespace Path
variable {x : Row} {r w : Int} {z : Bool}

theorem send (p : Path x r w z) : frame x (travel r w) r=(x r ^^ z) := by
  have a := p.order
  cases z with
  | true =>
    have c : Clear x w (w-r).toNat := fun i l u => p.gap i (by omega) u
    have g := c.complement p.first (by omega)
    rw [HeadContact.write,show w-↑(w-r).toNat=r by omega] at g
    exact g.trans (by simp)
  | false =>
    have e : ∀ i, r<i → i≤r+2*↑(travel r w) → x i=false := by
      intro i l u
      by_cases h : i=w
      · rw [h,p.first]
      by_cases d : i=w+1
      · rw [d,p.second]
      exact p.gap i l (by unfold travel at u;omega)
    rw [hold e]
    simp

theorem diagnostic (p : Path x r w z) :
    frame (Socket.replace x w (!z)) (travel r w) r=(!frame x (travel r w) r) := by
  have o := p.order
  have e : Path (Socket.replace x w (!z)) r w (!z) := by
    refine ⟨o,by simp [Socket.replace],by simp [Socket.replace],?_⟩
    intro i l u
    rw [Socket.replace,if_neg (by omega),p.gap _ l u]
  rw [e.send,p.send,Socket.replace,if_neg (by omega)]
  cases z <;> simp

/-- When the actual continuation reads the bit unchanged, this
remains true after replacing the whole payload at and below r.
Only equality on the strict upper side is needed. -/
theorem reuse {x y : Row} {t : Nat} (h : frame x t r=x r)
    (u : ∀ k>r, y k=x k) :
    frame y t r=y r ∧ ∀ k>r, frame y t k=frame x t k := by
  constructor
  · by_cases a : y r=x r
    · have b : ∀ k≥r, y k=x k := by
        intro k l
        by_cases q : k=r
        · rwa [q]
        exact u _ (by omega)
      rw [Ruler.same b _ _ (Int.le_refl _),h,a]
    have c := (Ruler.front (show Rightmost y x r from ⟨a,u⟩) t).1
    rw [h] at c
    exact (show ∀ a b c : Bool, a≠c → b≠c → a=b by decide) _ _ _ c a
  exact fun k hk => Ruler.same (a:=r+1) (fun i hi => u i (by omega)) _ k (by omega)

end Path
end Rule30.Rotor.Front.Pair.Compass.Pulse
