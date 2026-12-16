import Rule30.TrackChimeCycleDetect
import Rule30.TrackEchoCopies

namespace Rule30.TrackBoundary
open Ruler (frame)
open Rotor.Front.Pair.Compass.Queue
open TrackChime.Cycle (delta search bound returns)
open ForwardLoom.B75
set_option Elab.async false
variable {x y : Row} {R p n t i j k : Nat} {d a : Int}

/-- A returning controller need not change any register bit. -/
def West (x : Row) (R : Nat) :=
  0<R ∧ ∀i : Int,i<0 → run x R i=x i

theorem shifted (x : Row) (p t : Nat) (i : Int) :
    run (frame x p) t i=run x (p+t) (i+↑p) := by
  have e := congrFun (Ruler.add x p t) (i-↑t)
  rw [frame,frame,Int.sub_add_cancel,show i-↑t+↑(p+t:Nat)=i+↑p by omega] at e
  exact e.symm

theorem westMoving (g : West x R) (h : a< -2*↑p) :
    run (frame x p) R a=frame x p a := by
  rw [shifted,Nat.add_comm,run_add,frame]
  exact light_cone (fun _ _ hi => g.2 _ (by omega))

/-- A finite comparison together with a returning eastern header
decides whether this is a global moving period. -/
theorem global (g : West x R) (h : ∀i : Int,-2*↑p-↑R≤i → frame x p i=x i) :
    frame x p=x := by
  apply Classical.byContradiction
  intro e
  obtain ⟨i,w⟩ := exists_rightmost (r:= -2*↑p-↑R) e (fun _ l => h _ (by omega))
  have u : i< -2*↑p-↑R :=
    Int.lt_of_not_ge fun a => w.1 (h _ a)
  have b := (w.after R).1
  rw [westMoving g (by omega),g.2 _ (by omega)] at b
  exact b (w.2 _ (by have := g.1;omega))

def limit (d : Int) (p R : Nat) := (d+2*↑p+↑R).toNat
def index (x : Row) (d : Int) (p R : Nat) := Odometer.first (delta x d p) (limit d p R)
def tap (x : Row) (d : Int) (p R : Nat) := d-↑(index x d p R)

theorem exact (g : West x R) (h : ∀i≥d,frame x p i=x i) :
    frame x p (tap x d p R)=x (tap x d p R) ↔ frame x p=x := by
  constructor
  · intro v
    have q : delta x d p (index x d p R)=false := by
      unfold tap at v
      rw [delta,v,Bool.xor_self]
    obtain ⟨_,f,u⟩ := Odometer.first_spec (delta x d p) (limit d p R)
    have a : index x d p R=limit d p R := u q
    apply global g
    intro i lo
    by_cases b : d≤i
    · exact h i b
    have w : delta x d p (d-i).toNat=false := by
      by_cases r : (d-i).toNat<index x d p R
      · exact f _ r
      rw [show (d-i).toNat=index x d p R by unfold limit at a;omega]
      exact q
    rw [delta,show d-↑(d-i).toNat=i by omega] at w
    exact (show ∀a b : Bool,(a ^^ b)=false → a=b by decide) _ _ w
  intro z
  rw [z]

end Rule30.TrackBoundary
