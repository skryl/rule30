import Rule30.TransitFrontRegister
import Rule30.CompassPulseMask

/-!
A stationary return can force arbitrarily many moving counter digits.
Suppose the western stock is restored every 69537 ticks and the bit at
site 5 changes on arbitrarily late turns. Any sufficiently late change
witnesses failure of a proposed right-moving period. A blank eastern
tail then makes each rightmost discrepancy a real counter digit.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake
open Ruler Transit.Front
open Rotor.Front.Pair.Compass.Pulse (dark)
set_option Elab.async false

def West (x : Row) := ∀ i : Int, i<0 → run x 69537 i=x i
def Change (x : Row) (k : Nat) :=
  run x (69537*k+69537) 5≠run x (69537*k) 5
def Live (x : Row) := ∀ j, ∃ k, j≤k ∧ Change x k
def Clear (x : Row) (b : Int) := ∀ j>b,x j=false

variable {x : Row} {b : Int} {r : Nat → Int}

/-- Translating by d ticks would replace the two readings of site 5 by
two readings of the same negative site on consecutive turns. -/
theorem clash (h : ∀ k, West (run x (69537*k))) {j k : Nat}
    (pos : 0<j) (l : j≤k) (v : Change x k) :
    ¬∀ i≥(5:Int)-↑(69537*k:Nat)-69537, frame x (69537*j) i=x i := by
  intro g
  let a := (5:Int)-↑(69537*j:Nat)
  have sameAt (u : Nat) (s : u≤69537*(k-j)+69537) :
      run x (69537*j+u) 5=run x u a := by
    have e := same g u (a-↑u) (by unfold a;omega)
    rw [←add,frame,frame,show a-↑u+↑(69537*j+u:Nat)=5 by unfold a;omega,
      Int.sub_add_cancel] at e
    exact e
  apply v
  rw [show 69537*k+69537=69537*j+(69537*(k-j)+69537) by omega,
    show 69537*k=69537*j+69537*(k-j) by omega,
    sameAt _ (by omega),sameAt _ (by omega),run_add x (69537*(k-j))]
  exact h _ a (by unfold a;omega)

theorem located (h : ∀ k, West (run x (69537*k))) (e : Clear x b)
    {j k : Nat} (pos : 0<j) (l : j≤k) (v : Change x k) :
    ∃ i, Rightmost (frame x (69537*j)) x i ∧
      (5:Int)-↑(69537*k:Nat)-69537≤i ∧ i<b := by
  have z := clash h pos l v
  have stop (i : Int) (u : i>b) : frame x (69537*j) i=x i :=
    ((dark e _).2 i u).trans (e i u).symm
  obtain ⟨i,g⟩ := exists_rightmost (fun eq => z (fun t _ => congrFun eq t)) stop
  refine ⟨i,g,Int.le_of_not_gt (fun q => z (fun t u => g.2 t (by omega))),?_⟩
  by_cases a : i=b
  · subst i
    exact False.elim (g.1 (dark e _).1)
  exact Int.lt_of_not_ge (fun u => g.1 (stop _ (by omega)))

theorem digits (h : ∀ k, West (run x (69537*k))) (e : Clear x b) (v : Live x) :
    ∃ r, Rays x 69537 r ∧ ∀ i, r i<b := by
  have pick (i : Nat) : ∃ a, Rightmost (frame x (69537*2^i)) x a ∧ a<b := by
    obtain ⟨k,l,c⟩ := v (2^i)
    obtain ⟨a,u,_,w⟩ := located h e (Nat.two_pow_pos i) l c
    exact ⟨a,u,w⟩
  exact ⟨fun i => Classical.choose (pick i),
    fun i => (Classical.choose_spec (pick i)).1,
    fun i => (Classical.choose_spec (pick i)).2⟩

/-- A right-moving period would freeze the stationary bit forever. -/
theorem freezes (h : ∀ k, West (run x (69537*k))) {j : Nat} (pos : 0<j)
    (ret : frame x (69537*j)=x) (k : Nat) (l : j≤k) :
    run x (69537*k+69537) 5=run x (69537*k) 5 := by
  exact Classical.byContradiction (fun v => clash h pos l v (fun i _ => congrFun ret i))

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake
