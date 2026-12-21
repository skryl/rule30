import Rule30.BobbinLogicReturnCyclerTwinExcursion
import Rule30.BobbinLogicAffinePower

/-! The mass of a target unit on a live path controls how far the
Turing head can have moved towards that unit. Compare a physical
population perturbation on the initial and final sides. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Duo
open Turing
open Action (act below rep)
open Energy (mass)

set_option Elab.async false

variable {σ : Type} {p : Table σ} {u : Program σ} {c t : Config σ} {l r : Nat}

def unitAt (f : Frame) (west : Bool) := if west then f.west else f.east

def expand (u : Program σ) (c : Config σ) (west : Bool) (n : Nat) :=
  extra u c (if west then n else 0) (if west then 0 else n)

theorem law (a w b : Tape) (h : Nat) :
    ∃m k, ∀n, mass (turns (board (a++rep w (5^h*n)++b)) h).ones=n*m+k := by
  let z := board (a++b)
  let s := clock z h
  let u := [2]++a
  let v := rep w (5^h)
  have l : s.length=h := clockLength z h
  have q : act v (act u s)=act u s := Affine.hidden _ _ _ (by rw [Action.length,l];omega)
  have r : 4::act (u++b) s=s++[(turns z h).write] := by
    rw [show u++b=[2]++(a++b) by rw [←List.append_assoc]]
    exact actual z h
  refine ⟨mass (below v (act u s)),mass (below u s)+mass (below b (act u s)),?_⟩
  intro n
  obtain ⟨f,g⟩ := separate q b n
  rw [Action.append] at r
  rw [←f] at r
  have i := Scale.closes r
  rw [l] at i
  rw [board,rep.mul,←List.append_assoc,←List.append_assoc,i]
  dsimp only
  rw [g,mass.join,mass.join,mass.repEq]
  omega

theorem sideLaw (u : Program σ) (c : Config σ) (west : Bool) (h : Nat) :
    ∃m k, ∀n, mass (turns (board (expand u c west (5^h*n))) h).ones=n*m+k := by
  let f := layoutAt u c
  let a := f.front++rep f.west (number u.radix c.west)
  let b := f.middle++rep f.east (number u.radix c.east)
  cases west
  · simpa only [a,b,f,expand,extra,word,Bool.false_eq_true,if_false,Nat.add_zero,rep.add,
      List.append_assoc] using law (a++b) f.east f.last h
  · simpa only [a,b,f,expand,extra,word,if_true,Nat.add_zero,rep.add,List.append_assoc] using
      law a f.west (b++f.last) h

theorem sizeSide (u : Program σ) (c : Config σ) (west : Bool) (n : Nat) :
    mass ([2]++expand u c west n)=
      n*mass (unitAt (layoutAt u c) west)+mass ([2]++expand u c west 0) := by
  cases west <;> simp only [expand,extra,word,unitAt,Bool.false_eq_true,if_false,if_true,mass.join,
      mass.repEq,Nat.add_mul,Nat.add_zero,Nat.zero_mul] <;> omega

theorem Path.active (g : Path p c t l r) (e : (p t.state t.head).isSome=true) :
    (p c.state c.head).isSome=true := by
  cases g with
  | stop => exact e
  | left h | right h => rw [h];rfl

theorem Path.width (g : Path p c t l r) (a : passes p u) (e : (p t.state t.head).isSome=true)
    (x y : Nat) :
    mass (turns (board (extra u c (u.radix^(l+r)*x) (u.radix^(l+r)*y))) (u.period*(l+r))).ones=
    mass ([2]++extra u t (u.radix^(2*r)*x) (u.radix^(2*l)*y)) := by
  have j : Extended p u c (u.radix^(l+r)*x) (u.radix^(l+r)*y)
      (board (extra u c (u.radix^(l+r)*x) (u.radix^(l+r)*y))) :=
    ⟨fun _ => ⟨_,rfl,Calls.Ages.Fold.Same.refl _⟩,fun h => by rw [g.active e] at h;contradiction⟩
  obtain ⟨w,v,q⟩ := (g.replay a j).1 e
  rw [v,board]
  have b := (Calls.Ages.Fold.Same.refl [2]).join q
  have d := congrArg (fun z : State => z.ones.length) b
  exact (mass.length _ 0).symm.trans (d.trans (mass.length _ 0))

def away (west : Bool) (l r : Nat) : Nat := if west then r else l

theorem Path.length (g : Path p c t l r) (a : passes p u) (e : (p t.state t.head).isSome=true)
    (west : Bool) (x : Nat) :
    mass (turns (board (expand u c west (u.radix^(l+r)*x))) (u.period*(l+r))).ones=
    u.radix^(2*away west l r)*x*mass (unitAt (layoutAt u t) west)+
      mass ([2]++expand u t west 0) := by
  rw [←sizeSide]
  cases west
  · simpa only [expand,away,Bool.false_eq_true,if_false,Nat.mul_zero] using g.width a e 0 x
  · simpa only [expand,away,if_true,Nat.mul_zero] using g.width a e x 0

theorem Path.divides (g : Path p c t l r) (a : passes p u) (e : (p t.state t.head).isSome=true)
    (west : Bool) :
    u.radix^(l+r) ∣ u.radix^(2*away west l r)*5^(u.period*(l+r))*
      mass (unitAt (layoutAt u t) west) := by
  let h := u.period*(l+r)
  obtain ⟨x,y,q⟩ := sideLaw u c west h
  have j := q 0
  have b := g.length a e west 0
  simp only [h,Nat.mul_zero,Nat.zero_mul,Nat.zero_add] at j b
  have k := q (u.radix^(l+r))
  rw [Nat.mul_comm (5^h),g.length a e west,b.symm.trans j] at k
  exact ⟨x,Nat.add_right_cancel k⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Duo
