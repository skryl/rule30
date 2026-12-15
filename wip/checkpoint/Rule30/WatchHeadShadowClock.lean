import Rule30.WatchHeadShadowFront

/-! XOR with the receiver's own initial word identifies the blank
logical state. Each physical fifteen-tick return is unitriangular
on these coordinates. The traveling pulse supplies all tap bounds. -/
namespace Rule30.HeadShadow
open Packet Plan.Packed Ruler HeadChip HeadFork
open HeadLift (beat drive belt Rail Quiet)
open Quad.Glider.Courier (Below paste)

open Arithmetic (Transform Unitriangular iterate)

theorem xorFrame {x y : Row} {j : Int} (h : ∀ i>j,x i=y i) (t : Nat) :
    (frame x t j ^^ frame y t j)=(x j ^^ y j) := by
  by_cases b : x j=y j
  · have c : ∀ i≥j,x i=y i := by
      intro i l
      by_cases g : i=j
      · rwa [g]
      exact h i (by omega)
    simp [same c t j (Int.le_refl _),b]
  exact (show ∀ a b c d : Bool,a≠b → c≠d → (c ^^ d)=(a ^^ b) by decide)
    _ _ _ _ b (front (show Rightmost x y j from ⟨b,h⟩) t).1

namespace Receiver

variable (e : Receiver)

def phase (m : Nat) := frame e.seed (15*m)
def register (x : Row) : Arithmetic.Tape :=
  fun i => x (e.j-1-↑i) ^^ e.seed (e.j-1-↑i)
def attach (v : Arithmetic.Tape) : Row :=
  fun k => if k<e.j then v (e.j-1-k).toNat ^^ e.seed k else e.seed k
def update : Transform := fun v => e.register (frame (e.attach v) 15)

theorem attached (v : Arithmetic.Tape) (i : Nat) :
    e.attach v (e.j-1-↑i)=(v i ^^ e.seed (e.j-1-↑i)) := by
  rw [attach,if_pos (by omega),show (e.j-1-(e.j-1-↑i)).toNat=i by omega]

theorem lawful : Unitriangular e.update := by
  intro u v i h
  have r : ∀ k>e.j-1-↑i,e.attach u k=e.attach v k := by
    intro k l
    rw [attach,attach]
    split
    · rw [h _ (by omega)]
    rfl
  simp only [update,register]
  have f : ∀ a b c : Bool,((a ^^ c) ^^ (b ^^ c))=(a ^^ b) := by decide
  rw [f,xorFrame r,e.attached,e.attached,f]

theorem restore (m : Nat) : e.attach (e.register (e.phase m))=e.phase m := by
  funext i
  rw [attach]
  split
  · rw [register,show e.j-1-↑(e.j-1-i).toNat=i by omega]
    simp
  exact (e.reset m i (by omega)).symm

theorem returns (m : Nat) :
    iterate e.update m Odometer.blank=e.register (e.phase m) := by
  induction m with
  | zero =>
    funext i
    change false=_
    simp [phase,origin,register]
  | succ m ih =>
    change e.update (iterate e.update m Odometer.blank)=_
    rw [ih,update,e.restore,phase,phase,Nat.mul_succ,add]

def witness (n : Nat) := Odometer.first (e.register (e.phase n)) (e.bound n)

theorem found (n : Nat) (l : 0<n) :
    e.register (e.phase n) (e.witness n)=true := by
  obtain ⟨_,a,b⟩ := Odometer.first_spec (e.register (e.phase n)) (e.bound n)
  apply (show ∀ v : Bool,(v=false → False) → v=true by decide)
  intro f
  have eq : e.witness n=e.bound n := b f
  apply e.noReturn n l
  intro i h
  by_cases g : e.j≤i
  · exact e.reset n i g
  let k := (e.j-1-i).toNat
  have c : e.register (e.phase n) k=false := by
    by_cases d : k=e.witness n
    · rw [d];exact f
    exact a k (show k<e.witness n by unfold k at *;omega)
  rw [register,show e.j-1-↑k=i by unfold k;omega] at c
  exact (show ∀ a b : Bool,(a ^^ b)=false → a=b by decide) _ _ c

def clock : Odometer.Clock where
  step := e.update
  lawful := e.lawful
  bound := fun i => e.witness (2^i)
  live := by
    intro i
    rw [e.returns]
    exact e.found _ (Nat.two_pow_pos i)

end Receiver

end Rule30.HeadShadow
