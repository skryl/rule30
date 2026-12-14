import Rule30.QuickLibraryChainInput

/-!
All locations, delays and polarities are given by bounded searches.
The bounds suffice for every input of the continuing pair reader.
No trace or result of a search is assumed.
-/
namespace Rule30.Quick.Seven.Library.Chain
open Braid

def seek (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => if f 0 then 0 else seek (fun i => f (i+1)) n + 1

private theorem found {n : Nat} {f : Nat → Bool} (h : ∃ i<n, f i=true) :
    seek f n<n ∧ f (seek f n)=true ∧ ∀ i<seek f n, f i=false := by
  induction n generalizing f with
  | zero => obtain ⟨_,lt,_⟩ := h;omega
  | succ n ih =>
    rw [seek]
    split
    next a => exact ⟨by omega,a,fun _ l => by omega⟩
    next a =>
      have e : ∃ i<n, f (i+1)=true := by
        obtain ⟨i,lt,v⟩ := h
        cases i with
        | zero => contradiction
        | succ i => exact ⟨i,by omega,v⟩
      obtain ⟨lt,u,s⟩ := ih e
      refine ⟨Nat.succ_lt_succ lt,u,?_⟩
      intro i hi
      cases i with
      | zero => cases v : f 0 <;> simp [v] at a ⊢
      | succ i => exact s i (Nat.lt_of_succ_lt_succ hi)

def span (e : Nat) := 192*2^e

def changed (x : Row) (e i : Nat) :=
  x (31-↑i) != moving x (span e) (31-↑i)

def ray (x : Row) (e : Nat) : Int := 31-↑(seek (changed x e) (31+274*2^e))

def Levels (x : Row) := ∀ e, Flip x (span e) (ray x e)

theorem double (e : Nat) : span (e+1)=2*span e := by
  unfold span
  rw [Nat.pow_succ]
  omega

theorem positive (e : Nat) : 0<span e := Nat.mul_pos (by decide) (Nat.two_pow_pos _)

theorem levels (a : Bool) (s : Tape) : Levels (Braid.row a s) := by
  intro e
  let x := Braid.row a s
  have top (i : Int) (hi : 31<i) : x i=moving x (span e) i :=
    (Braid.blank a s i hi).trans ((Braid.closed a s).ahead (span e) i hi).symm
  have z := Braid.signal a s (2^e) (Nat.two_pow_pos _)
  have diff : x≠moving x (span e) := by
    intro u
    have h : moving x (span e+11) (-274*↑(2^e:Nat)+1)=false := z.2
    rw [moving_add,←u] at h
    exact Bool.noConfusion (h.symm.trans z.1)
  obtain ⟨r,u⟩ := exists_rightmost diff top
  have l : -274*↑(2^e:Nat)+1≤r := by
    apply Int.le_of_not_gt
    intro b
    have v := (Flip.later u 11).2 _ b
    exact Bool.noConfusion (z.1.symm.trans (v.trans z.2))
  have high : r≤31 := Int.le_of_not_gt (fun gt => u.1 (top _ gt))
  have some : ∃ i<31+274*2^e, changed x e i=true := by
    refine ⟨(31-r).toNat,by omega,?_⟩
    rw [changed,show (31:Int)-↑(31-r).toNat=r by omega,bne_iff_ne]
    exact u.1
  obtain ⟨_,atHit,before⟩ := found some
  rw [changed,bne_iff_ne] at atHit
  refine ⟨atHit,?_⟩
  intro i gt
  by_cases h : 31<i
  · exact top _ h
  change ray x e<i at gt
  unfold ray at gt
  have v := before (31-i).toNat (by omega)
  rw [changed,show (31:Int)-↑(31-i).toNat=i by omega,bne_eq_false_iff_eq] at v
  exact v

variable {x : Row} {e p b : Nat} {r s : Int}

theorem Levels.next (h : Levels x) (e : Nat) : Flip x (2*span e) (ray x (e+1)) :=
  double e ▸ h (e+1)

theorem Levels.order (h : Levels x) (e : Nat) : ray x (e+1)<ray x e :=
  separated (h e) (h.next e)

theorem Levels.depth (h : Levels x) (e i : Nat) :
    ray x (e+i)≤ray x e-↑i := by
  induction i with
  | zero => simp
  | succ i ih =>
    have g := h.order (e+i)
    rw [show e+(i+1)=e+i+1 by omega]
    omega

def differs (x : Row) (p : Nat) (s : Int) (b i : Nat) :=
  mask x s (b+i) != mask x s (p+(b+i))

def plan (x : Row) (p : Nat) (r s : Int) (b : Nat) : Plan :=
  let d := seek (differs x p s b) p
  ⟨d,moving x b r ^^ mask x s (b+d),near x s (b+d) || near x s (p+(b+d))⟩

theorem calibrated (h : Flip x p r) (g : Flip x (2*p) s) (b : Nat) :
    Link x p r s b (plan x p r s b) := by
  obtain ⟨d,lt,diff⟩ := difference g b
  have v : ∃ i<p, differs x p s b i=true :=
    ⟨d,lt,by rw [differs,bne_iff_ne];exact diff⟩
  obtain ⟨fast,e,early⟩ := found v
  rw [differs,bne_iff_ne] at e
  let z := seek (differs x p s b) p
  let c := mask x s (b+z)
  let a := moving x b r
  refine ⟨h,g,fast,?_,?_,?_⟩
  · intro i hi
    have q := early i hi
    rwa [differs,bne_eq_false_iff_eq] at q
  · intro m
    change mask x s (slot p (b+z) m)=(moving x (slot p b m) r ^^ (a ^^ c))
    induction m with
    | zero =>
      rw [show slot p (b+z) 0=b+z by simp [slot],show slot p b 0=b by simp [slot]]
      change c=(a ^^ (a ^^ c))
      cases a <;> cases c <;> rfl
    | succ m ih =>
      rw [alternate g e,source h,ih]
      simp
  exact controlled g e

end Rule30.Quick.Seven.Library.Chain
