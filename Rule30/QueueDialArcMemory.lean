import Rule30.QueueDialArcAppend

/-! The single walking marker can encode the entire remaining queue.
Observe its position at the second reversal of a live append. The
order of all first differences, on its own, is input independent. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Arc
open Pulse (Word)
open Gong (release)
open Ruler (frame)
local notation "seed" => Anchor.seed
local notation "depth" => Anchor.depth
local notation "root" => Beacon.code.row []
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 650000

def atTurn (x : Row) (s : Nat) (b : Bool) (t : Nat) (p : Int) :=
  ∃r q h z,first x s r ∧ first x (r+1) q ∧ first x (q+1) h ∧
    home s (if b then r else q) z ∧ home z h t ∧ p=site z h h

theorem occurs (x : Row) (s : Nat) (b : Bool) (t : Nat) :
    push x s false b t ↔ ∃p,atTurn x s b t p := by
  rw [push,if_neg (by decide : ¬false=true)]
  constructor
  · rintro ⟨r,q,h,z,e,g,f,a,l⟩
    exact ⟨_,r,q,h,z,e,g,f,a,l,rfl⟩
  rintro ⟨p,r,q,h,z,e,g,f,a,l,_⟩
  exact ⟨r,q,h,z,e,g,f,a,l⟩

variable (w : Word)

theorem position (n : Nat) (c : Bool) (v : Word) (b : Bool) (t : Nat) (p : Int)
    (g : atTurn (seed w) (release (3*n) (c::v)) b t p) :
    p= -↑(release (3*n) (c::v))-↑(Pin.span (3*n) (c::v)*2*b.toNat : Nat) := by
  obtain ⟨r,q,h,z,e,y,f,a,_,rfl⟩ := g
  have l : 0<release (3*n) (c::v) := Nat.mul_pos (Nat.two_pow_pos _) (by omega)
  rw [firstRecord w _ _ l] at e
  obtain rfl := Orbit.uniqueFirst _ _ _ _ e (Orbit.liveFirst (3*n) c v)
  have r := Orbit.next _ (Nat.lt_of_lt_of_le l e.1) e.2.1
  rw [firstRecord w _ _ (by omega)] at y
  obtain rfl := Orbit.uniqueFirst _ _ _ _ y r
  have k := Orbit.next _ (Nat.lt_of_lt_of_le (Nat.succ_pos _) y.1) y.2.1
  rw [firstRecord w _ _ (by omega)] at f
  obtain rfl := Orbit.uniqueFirst _ _ _ _ f k
  rw [returns] at a
  cases b <;> simp [site] at * <;> omega

theorem identifies (n : Nat) (c d : Bool) (v u : Word) (b : Bool) (s t : Nat) (p : Int)
    (e : v.length=u.length)
    (g : atTurn (seed w) (release (3*n) (c::v)) b s p)
    (h : atTurn (seed w) (release (3*n) (d::u)) b t p) : c::v=d::u := by
  have a := position w _ _ _ _ _ _ g
  have y := position w _ _ _ _ _ _ h
  rw [Pin.span,List.length_cons,e] at a
  rw [Pin.span,List.length_cons] at y
  have l : release (3*n) (c::v)=release (3*n) (d::u) := by omega
  rw [release,release] at l
  have f := Nat.mul_left_cancel (Nat.two_pow_pos _) l
  have m : body (c::v)=body (d::u) := by omega
  exact Pin.injective (by rw [Pin.seed,Pin.seed,m])

def comparison (x : Row) (s t : Nat) :=
  ∃z r,Glint.flash x s z=true ∧ Glint.flash x t r=true ∧ z≤r

theorem order (s t i j k l : Nat) (a : s=2^i*(2*k+1)) (b : t=2^j*(2*l+1)) :
    comparison (seed w) s t ↔ i≤j := by
  simp only [comparison,Glint.detects w _ i k a,Glint.detects w _ j l b]
  constructor
  · rintro ⟨z,r,rfl,rfl,h⟩
    exact Nat.le_of_not_gt fun f => Nat.not_le.mpr (Anchor.ordered w f) h
  intro h
  refine ⟨_,_,rfl,rfl,?_⟩
  rcases Nat.eq_or_lt_of_le h with f|f
  · subst j;exact Nat.le_refl _
  exact Nat.le_of_lt (Anchor.ordered w f)

theorem common (v : Word) (s t : Nat) (a : 0<s) (b : 0<t) :
    comparison (seed w) s t ↔ comparison (seed v) s t := by
  obtain ⟨i,k,f⟩ := Ruler.decompose _ a
  obtain ⟨j,l,g⟩ := Ruler.decompose _ b
  rw [order w _ _ _ _ _ _ f g,order v _ _ _ _ _ _ f g]

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Arc
