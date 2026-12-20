import Rule30.BobbinLogicReturnNormalTemplate

/-! Solve two arbitrary word templates on the same unknown at any
fixed depth. Different numbers of occurrences modulo five suffice.
The solution action is unique, and every deeper solution agrees on
all shorter histories. No infinite-horizon tape is assumed. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Normal.Solver
open Action (act inv rep)
open Branch (Same Rel Valid)
set_option Elab.async false

variable {n m : Nat} {R S : Rel} {x y e : Tape} {p q : Template}

def iterate (n : Nat) (p q : Template) (init : Tape) : Nat → Tape
  | 0 => init
  | j+1 => update n p q (iterate n p q init j)

def solution (n : Nat) (p q : Template) := iterate n p q [] (budget n)

theorem solve (n : Nat) (d : Regular p q) :
    Same n (p.fill (solution n p q)) (q.fill (solution n p q)) := by
  exact layers n (fun j R => R (p.fill (iterate n p q [] j)) (q.fill (iterate n p q [] j)))
    trivial (fun _ _ _ l g => l.lift d g)

theorem Layer.unique (l : Layer n R S) (d : Regular p q)
    (a : Same n (p.fill x) (q.fill x)) (b : Same n (p.fill y) (q.fill y))
    (g : R x y) : S x y := by
  let t := inv n x ++ y
  have e : R t [] := l.r.trans (l.r.left _ (l.r.sym g)) (l.r.remove _)
  have j : S (x++t) y := dropLeft l.s _ _
  have step (w : Template) : S (w.fill x++rep t w.size) (w.fill y) :=
    l.s.trans (l.s.sym (l.fill e w x)) (fill.congr l.s j w)
  have eq : S (rep t p.size) (rep t q.size) := by
    apply cancelLeft l.s (p.fill x)
    exact l.s.trans (step p) (l.s.trans (l.s.extendsSame b)
      (l.s.trans (l.s.sym (step q)) (l.s.right (l.s.sym (l.s.extendsSame a)) _)))
  have z := l.s.rep eq (gain p q)
  rw [←Action.rep.mul,←Action.rep.mul,Nat.mul_comm p.size,Nat.mul_comm q.size] at z
  have k := l.s.trans (l.s.sym z) (l.congr e (coefficient d))
  rw [Nat.add_comm 1,Action.rep.back] at k
  have u : S [] t := by
    apply cancelLeft l.s (rep t (gain p q*q.size))
    rw [List.append_nil]
    exact k
  exact l.s.trans (by simpa using l.s.left x u) j

theorem unique (d : Regular p q)
    (a : Same n (p.fill x) (q.fill x)) (b : Same n (p.fill y) (q.fill y)) :
    Same n x y :=
  layers n (fun _ R => R x y) trivial (fun _ _ _ l => l.unique d a b)

theorem coherent (d : Regular p q) (l : m≤n) :
    Same m (solution m p q) (solution n p q) :=
  unique d (solve m d) ((solve n d).smaller l)

theorem prescribed {p : Template} (h : phase p.size≠0) (n : Nat) (w : Tape) :
    Same n (p.fill (solution n p (fixed w))) w := by
  have d : Regular p (fixed w) := h
  have e := solve n d
  rwa [fixed.fill] at e

theorem injective {p : Template} (h : phase p.size≠0) :
    Same n (p.fill x) (p.fill y) ↔ Same n x y := by
  refine ⟨fun e => ?_,fun g => fill.congr (Branch.sameValid n) g p⟩
  have d : Regular p (fixed (p.fill y)) := h
  apply unique d
  · rwa [fixed.fill]
  rw [fixed.fill]
  exact (Branch.sameValid n).refl _

theorem all {p : Template} (h : phase p.size≠0) :
    Stack.Same (p.fill x) (p.fill y) ↔ Stack.Same x y := by
  constructor
  · intro e s
    exact (injective (n:=s.length) h).mp (fun t _ => e t) s rfl
  intro e s
  exact (injective (n:=s.length) h).mpr (fun t _ => e t) s rfl

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Normal.Solver
