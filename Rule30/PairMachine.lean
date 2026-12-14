import Rule30.PairPeriod

/-!
A two-register NAND recurrence on one trajectory. An optional bit
chooses which of two operations is executed first. In both orders
the old first bit enters the new second register with a known sign.
-/
namespace Rule30.Rotor.Front.Pair
open Ruler

theorem raw (p : Program) (x y : Bool) : seed p (x,y) 0=x ∧ seed p (x,y) 34=y := by
  have e := (observe p (x,y) 0).1
  rw [show cost duration p 0=0 by rfl,show atSite p 0=0 by rfl,state,sample] at e
  exact Prod.mk.inj e

theorem NAND (x y : Bool) (n : Nat) :
    let w := seed loop (x,y)
    let t := 1560*n
    let j : Int := -403*n
    run w (t+1560) (j-403)=!(run w t j && run w t (j+34)) ∧
    run w (t+1560) (j-403+34)=run w t j := by
  dsimp only
  have h := shift_nand (compact loop (x,y)) n
  rw [seed,translated,translated,translated,translated,
    show (-403:Int)*n-403+ -2456= -2456-403*n-403 by omega,
    show (-403:Int)*n+ -2456= -2456-403*n by omega,
    show (-403:Int)*n+34+ -2456= -2456-403*n+34 by omega,
    show (-403:Int)*n-403+34+ -2456= -2456-403*n-403+34 by omega]
  exact h

theorem support (n : Nat) (x y : Bool) (j : Int)
    (outside : j< -1-1963*n ∨ 76≤j) : finite loop (x,y) n j=false :=
  patch _ _ _ _ (by rw [(normal n).2.1];omega)

theorem run_prefix (x y : Bool) {k n : Nat} (le : k≤n) :
    sample (finite loop (x,y) n) (1560*k) (-403*k)=state loop (x,y) k := by
  have e := replay loop (x,y) le
  rw [(normal k).1,atSite,(normal k).2.2,
    show (-2456:Int)-403*k+2456= -403*k by omega] at e
  exact e

def order (b : Program) : Program := fun i =>
  if i%2=0 then b (i/2) else !(b (i/2))

theorem even (b : Program) (n : Nat) : order b (2*n)=b n := by
  rw [order,if_pos (by omega),show 2*n/2=n by omega]

theorem odd (b : Program) (n : Nat) : order b (2*n+1)=!(b n) := by
  rw [order,if_neg (by omega),show (2*n+1)/2=n by omega]

theorem clock (b : Program) (n : Nat) :
    cost duration (order b) (2*n)=1755*n ∧ cost width (order b) (2*n)=2206*n ∧
    atSite (order b) (2*n)= -451*n := by
  have e : cost duration (order b) (2*n)=1755*n ∧ cost width (order b) (2*n)=2206*n := by
    induction n with
    | zero => exact ⟨rfl,rfl⟩
    | succ n ih =>
      rw [show 2*(n+1)=2*n+1+1 by omega,cost,cost,cost,cost,even,odd,ih.1,ih.2]
      cases b n <;> simp only [Bool.not_true,Bool.not_false,duration,width,if_true,if_false,
        Bool.false_eq_true] <;> constructor <;> omega
  exact ⟨e.1,e.2,by rw [atSite,site,e.1,e.2];omega⟩

theorem controlled (b : Program) (x y : Bool) (n : Nat) :
    let w := seed (order b) (x,y)
    let t := 1755*n
    let j : Int := -451*n
    let c := run w t (j-29)
    let u := run w t j
    let v := run w t (j+34)
    c=b n ∧ sample w (t+1755) (j-451)=(!(u && (v ^^ c)),!(u ^^ c)) := by
  dsimp only
  have a := observe (order b) (x,y) (2*n)
  have d := (observe (order b) (x,y) (2*(n+1))).1
  rw [(clock b n).1,(clock b n).2.2,even] at a
  rw [(clock b (n+1)).1,(clock b (n+1)).2.2,
      show 1755*(n+1)=1755*n+1755 by omega,
      show (-451:Int)*↑(n+1:Nat)= -451*n-451 by omega,
      show 2*(n+1)=2*n+1+1 by omega,state,state,even,odd,← a.1] at d
  refine ⟨a.2,?_⟩
  rw [d,a.2]
  exact (show ∀ (c x y : Bool), act (!c) (act c (x,y))=
    (!(x && (y ^^ c)),!(x ^^ c)) by decide) _ _ _

end Rule30.Rotor.Front.Pair
