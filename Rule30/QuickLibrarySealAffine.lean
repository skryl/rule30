import Rule30.QuickLibrarySealReach

/-!
At any even delay the map on three consecutive rays, with arbitrary
fixed data above them, is affine. A changing first bit leaves precisely
five other binary coefficients to identify.
-/
namespace Rule30.Quick.Seven.Library.Seal
open Braid

abbrev Bits := Bool × Bool × Bool
abbrev Keys := Bool × Bool × Bool × Bool × Bool

def read (x : Row) (r : Int) : Bits := (x r,x (r-1),x (r-2))

def map (u : Bool) (s : Keys) (x : Bits) : Bits :=
  let (a,b,g,d,k) := s
  let (y,v,w) := x
  (y ^^ u, v ^^ (a && y) ^^ b, w ^^ (g && v) ^^ (d && y) ^^ k)

def one (e f : Bool) (x : Bits) : Bits :=
  let (y,v,w) := x
  (y ^^ (e || f), v ^^ (y || e), w ^^ (y || v))

def two (z e u h : Bool) (x : Bits) : Bits :=
  let (y,v,w) := x
  (y ^^ z, v ^^ ((y == e) && u), w ^^ ((y == v) && h))

theorem one_step (x : Row) (r : Int) (t : Nat) :
    read (moving x (t+1)) r=one (moving x t (r+1)) (moving x t (r+2)) (read (moving x t) r) := by
  rw [read,moving_step,moving_step,moving_step,show r-1+1=r by omega,
    show r-1+2=r+1 by omega,show r-2+1=r-1 by omega,show r-2+2=r by omega]
  simp only [read,one,Bool.or_comm]

private theorem identity (a b c d e : Bool) :
    ((a ^^ (b || c)) ^^ ((b ^^ (c || d)) || (c ^^ (d || e))))=
      (a ^^ ((b == c) && (d || e))) := by decide +revert +kernel

private theorem twice (x : Row) (r : Int) (t : Nat) :
    moving x (t+2) r=(moving x t r ^^
      ((moving x t (r+1) == moving x t (r+2)) && (moving x t (r+3) || moving x t (r+4)))) := by
  rw [show t+2=t+1+1 by omega,moving_step,moving_step,moving_step,moving_step,
    show r+1+1=r+2 by omega,show r+1+2=r+3 by omega,show r+2+1=r+3 by omega,
    show r+2+2=r+4 by omega,identity]

theorem two_step (x : Row) (r : Int) (t : Nat) :
    let e := moving x t (r+1)
    let f := moving x t (r+2)
    let i := moving x t (r+3)
    let j := moving x t (r+4)
    read (moving x (t+2)) r=two ((e == f) && (i || j)) e (f || i) (e || f) (read (moving x t) r) := by
  dsimp only
  rw [read,twice,twice,twice,show r-1+1=r by omega,show r-1+2=r+1 by omega,
    show r-1+3=r+2 by omega,show r-1+4=r+3 by omega,show r-2+1=r-1 by omega,
    show r-2+2=r by omega,show r-2+3=r+1 by omega,show r-2+4=r+2 by omega]
  simp only [read,two,Bool.beq_comm]

private def grow (s : Keys) (u e f h : Bool) : Keys :=
  let (a,b,g,d,k) := s
  (a ^^ f, b ^^ ((u == e) && f), g ^^ h, d ^^ ((!a) && h), k ^^ ((u == b) && h))

private theorem combine (s : Keys) (u z e f h : Bool) (x : Bits) :
    two z e f h (map u s x)=map (u ^^ z) (grow s u e f h) x := by
  have first (a b c : Bool) : ((a ^^ b) ^^ c)=(a ^^ (b ^^ c)) := by decide +revert
  have second (a b u e f y v : Bool) :
      (((v ^^ (a && y)) ^^ b) ^^ (((y ^^ u) == e) && f))=
        ((v ^^ ((a ^^ f) && y)) ^^ (b ^^ ((u == e) && f))) := by decide +revert +kernel
  have third (a b g d k u h y v w : Bool) :
      ((((w ^^ (g && v)) ^^ (d && y)) ^^ k) ^^
        (((y ^^ u) == ((v ^^ (a && y)) ^^ b)) && h))=
      (((w ^^ ((g ^^ h) && v)) ^^ ((d ^^ ((!a) && h)) && y)) ^^ (k ^^ ((u == b) && h))) := by
    decide +revert +kernel
  rcases s with ⟨a,b,g,d,k⟩
  rcases x with ⟨y,v,w⟩
  exact Prod.ext (first _ _ _) (Prod.ext (second _ _ _ _ _ _ _) (third _ _ _ _ _ _ _ _ _ _))

def Upper (r : Int) (x y : Row) := ∀ i>r, x i=y i

theorem even_map (x : Row) (r : Int) (m : Nat) :
    ∃ u s, ∀ y, Upper r y x → read (moving y (2*m)) r=map u s (read y r) := by
  induction m with
  | zero =>
    refine ⟨false,(false,false,false,false,false),?_⟩
    intro y _
    simp [map,read]
  | succ m ih =>
    obtain ⟨u,s,g⟩ := ih
    let e := moving x (2*m) (r+1)
    let f := moving x (2*m) (r+2)
    let i := moving x (2*m) (r+3)
    let j := moving x (2*m) (r+4)
    refine ⟨u ^^ ((e == f) && (i || j)),grow s u e (f || i) (e || f),?_⟩
    intro y h
    rw [Nat.mul_succ,two_step,g y h,above h _ (r+1) (by omega),above h _ (r+2) (by omega),
      above h _ (r+3) (by omega),above h _ (r+4) (by omega),combine]

variable {x : Row} {r : Int} {n : Nat}

theorem return_map (h : Flip x (periodAt n) r) :
    ∃ s, ∀ y, Upper r y x → read (moving y (periodAt n)) r=map true s (read y r) := by
  obtain ⟨u,s,g⟩ := even_map x r (36*2^n)
  rw [show 2*(36*2^n)=periodAt n by unfold periodAt; omega] at g
  have e : (moving x (periodAt n) r)=(x r ^^ u) := congrArg Prod.fst (g x (fun _ _ => rfl))
  cases u with
  | true => exact ⟨s,g⟩
  | false => simp at e; exact False.elim (h.1 e.symm)

end Rule30.Quick.Seven.Library.Seal
