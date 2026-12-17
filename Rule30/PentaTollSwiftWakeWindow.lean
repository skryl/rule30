import Rule30.PentaTollSwiftWakeUnit

/-!
A single path through the moving counter. Window m has a stationary
site and length 64(4m+3). It is followed immediately by window m+1
at the next site. Every tick from 1 on belongs to exactly one window.
The physical support of the digit from one window to the next is
the usual eastward ray. Every bit in the observed stream participates
in this transport, including the intervening sites between digit rays.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Window
open Ruler Transit.Front
set_option Elab.async false

def elapsed (m : Nat) := 64*(m+2*(m*m))
def width (m : Nat) := 64*(4*m+3)
def site (m : Nat) : Int := ↑(elapsed m)+5
def date (m j : Nat) := elapsed m+(j+1)
def raw (x : Row) (m j : Nat) := run x (date m j) (site m)
def offset (r : Nat → Int) (i : Nat) := (4-r (6+i)).toNat

theorem advance (m a : Nat) :
    elapsed (m+a)=elapsed m+(2*(2*m+a)+1)*(64*a) := by
  rw [Nat.mul_comm _ (64*a)]
  unfold elapsed
  simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc,Nat.mul_one]
  rw [Nat.mul_comm a m,Nat.mul_left_comm a 2 (2*m),Nat.mul_left_comm a 2 m,Nat.mul_left_comm a 2 a,Nat.mul_comm a m]
  omega

theorem step (m : Nat) : elapsed (m+1)=elapsed m+width m := by
  rw [advance]
  unfold width
  omega

theorem monotone {m k : Nat} (l : m≤k) : elapsed m≤elapsed k := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [advance]
  omega

theorem covers (t : Nat) (p : 0<t) :
    ∃ m, elapsed m<t ∧ t≤elapsed (m+1) := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases z : t=0
    · subst t;exact ⟨0,by decide,by decide⟩
    obtain ⟨m,l,u⟩ := ih (by omega)
    by_cases v : t<elapsed (m+1)
    · exact ⟨m,by omega,by omega⟩
    refine ⟨m+1,by omega,?_⟩
    rw [step (m+1)]
    unfold width
    omega

theorem unique {t m k : Nat} (a : elapsed m<t) (b : t≤elapsed (m+1))
    (c : elapsed k<t) (d : t≤elapsed (k+1)) : m=k := by
  rcases Nat.lt_trichotomy m k with l|l|l
  · have := monotone (m:=m+1) (k:=k) l
    omega
  · exact l
  have := monotone (m:=k+1) (k:=m) l
  omega

theorem transport (x : Row) (m j : Nat) :
    raw x (m+1) j=frame (run x (date m j)) (width m) (site m) := by
  rw [raw,frame,←run_add,site,site,date,date,step]
  congr 1 <;> omega

/-- Changing just this bit on the unmodified trajectory would change
every later observation at the same offset. This comparison does not
require changing any bit in the actual counter. -/
theorem sensitive {x y : Row} {m k : Nat} (l : m≤k) (j : Nat)
    (a : Rightmost y (run x (date m j)) (site m)) :
    run y (date k j-date m j) (site k)≠raw x k j := by
  have e := monotone l
  have z := (a.after (date k j-date m j)).1
  rw [←run_add,show date m j+(date k j-date m j)=date k j by unfold date;omega,
    show site m+↑(date k j-date m j:Nat)=site k by unfold date site;omega] at z
  exact z

variable {x : Row} {r : Nat → Int} {i m : Nat}

/-- The quadratic dates retain the exact power of two in a difference
of indices. Thus digit i flips after 2^i windows. -/
theorem edge (h : Rays x 1 r) (m i : Nat) :
    Rightmost (frame x (elapsed (m+2^i))) (frame x (elapsed m)) (r (6+i)) := by
  have a := h (6+i)
  rw [Nat.one_mul,Nat.pow_add,show 2^6=64 by decide] at a
  rw [advance,Nat.add_comm,add]
  exact front (Wake.odd a (2*m+2^i)) _

theorem compare (h : Rays x 1 r) (m i j : Nat) :
    Rightmost (frame x (date (m+2^i) j)) (frame x (date m j)) (r (6+i)) := by
  rw [date,date,add,add x]
  exact front (edge h m i) _

theorem framed (x : Row) (m j : Nat) : raw x m j=frame x (date m j) (4-↑j) := by
  rw [raw,frame,show 4-(j:Int)+↑(date m j)=site m by unfold date site;omega]

theorem atDigit (h : Rays x 1 r) (a : r 6=4) (i : Nat) :
    4-(↑(offset r i):Int)=r (6+i) := by
  by_cases e : i=0
  · subst i
    unfold offset
    simp [a]
  have v := h.earlier (show 6<6+i by omega)
  unfold offset
  omega

theorem flip (h : Rays x 1 r) (a : r 6=4) (m i : Nat) :
    raw x (m+2^i) (offset r i)=(!raw x m (offset r i)) := by
  rw [framed,framed,atDigit h a]
  exact (show ∀ u v : Bool,u≠v → u=(!v) by decide) _ _ (compare h m i _).1

theorem intact (h : Rays x 1 r) (a : r 6=4) (m i : Nat)
    {j : Nat} (l : j<offset r i) : raw x (m+2^i) j=raw x m j := by
  rw [framed,framed]
  exact (compare h m i j).2 _ (by have := atDigit h a i;omega)

theorem later (h : Rays x 1 r) (a : r 6=4) {i k : Nat}
    (l : i<k) : offset r i<offset r k := by
  have := h.earlier (show 6+i<6+k by omega)
  have u := atDigit h a i
  have v := atDigit h a k
  omega

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Window
