import Rule30.DoubleLiveRouteMuxWire

/-!
Compress four simultaneous-test lanes to one physical bit. The
logical sparse representation is useful for transferring the
verified clock and return theorems. Its one nonconstant lane at
each field is the literal phase-95 reading.
-/
namespace Rule30.Two.Grid.Mux
open Ray (Label State)
open Double.Live
open Triple (Program bitAt pair)
open Mirror (pitch owner mark rev)

variable {m h t i j k d x y : Nat}

def length (m : Nat) := span m+1
def fixed (b : Bool) : Cell := ⟨true,false,false,b⟩

def unitAt (p : Program m) (h x y t j r : Nat) : Cell :=
  let q := Residue.read m (owner m h t j)
  let v := owner m h t j/(m+1)
  if j<2*layer m h then
    if r=0 then fixed true
    else (circuit p q (r-1)).read (decide (h<x+v/width h)) (decide (h<y+v%width h))
  else fixed (Triple.clock m h t j r)

def block (m : Nat) (a : Train) (k : Nat) := drop a (length m*k)

def scatter (a : Train) (r : Nat) :=
  if a 0 then
    if r<4 then decide (r=0)
    else if r%4=pair (a 1) (a 2) then a (r/4) else false
  else if r<9 then a r else a 6

def expand (m : Nat) (a : Train) : Train := fun n =>
  scatter (block m a (n/Triple.length m)) (n%Triple.length m)

theorem expanded_at (m : Nat) (a : Train) (k : Nat) {r : Nat} (l : r<Triple.length m) :
    Triple.block m (expand m a) k r=scatter (block m a k) r := by
  have h : 0<Triple.length m := by unfold Triple.length;omega
  simp only [Triple.block,drop,expand,Nat.mul_add_div h,Nat.div_eq_of_lt l,
    Nat.add_zero,Nat.mul_add_mod,Nat.mod_eq_of_lt l]

theorem scatter_field (a : Train) (j : Nat) (h : a 0=true) :
    Triple.field (scatter a) j=a (j+1) := by
  have one (d : Nat) (l : d<4) : scatter a (Triple.slot j d)=
      if d=pair (a 1) (a 2) then a (j+1) else false := by
    rw [scatter,if_pos h,if_neg (show ¬Triple.slot j d<4 by unfold Triple.slot;omega),
      show Triple.slot j d%4=d by unfold Triple.slot;omega,
      show Triple.slot j d/4=j+1 by unfold Triple.slot;omega]
  rw [Triple.field,one _ (by decide),one _ (by decide),one _ (by decide),one _ (by decide)]
  cases a 1 <;> cases a 2 <;> simp [pair]

theorem scatter_zero (a : Train) : scatter a 0=a 0 := by
  cases e : a 0 <;> simp [scatter,e]

theorem field (m : Nat) (a : Train) (k : Nat)
    (h : Triple.block m (expand m a) k 0=true) (l : j<span m) :
    Triple.field (Triple.block m (expand m a) k) j=block m a k (j+1) := by
  rw [expanded_at _ _ _ (by unfold Triple.length;omega),scatter_zero] at h
  rw [← scatter_field _ _ h,Triple.field,Triple.field]
  repeat' rw [expanded_at _ _ _ (by unfold Triple.length Triple.slot;omega)]

theorem candidate (p : Program m) (q : Label m) (u v : Bool) (j : Nat) (l : d<4) :
    (Triple.candidate p q u v j d).out=if d=pair u v then bitAt p q u v j else false := by
  rcases show d=0 ∨ d=1 ∨ d=2 ∨ d=3 by omega with rfl|rfl|rfl|rfl <;>
    cases u <;> cases v <;> simp [Triple.candidate,Triple.Lane.out,pair]

private theorem pad (m h t j r : Nat) (l : 9≤r) :
    Triple.clock m h t j r=Triple.clock m h t j 6 := by
  obtain ⟨k,e⟩ : ∃ k, r-3=k+5 := ⟨r-8,by omega⟩
  simp only [Triple.clock,if_neg (show r≠0 by omega),if_neg (show r≠1 by omega),
    if_neg (show r≠2 by omega),e]
  rfl

theorem scatter_eq (p : Program m) (h x y t j : Nat) {a : Train}
    (g : ∀ r<length m, a r=(unitAt p h x y t j r).out)
    (r : Nat) (l : r<Triple.length m) :
    scatter a r=(Triple.unitAt p h x y t j r).out := by
  have v : 9<length m := by unfold length span;have := bit_pos m;omega
  have e := g 0 (by omega)
  by_cases u : j<2*layer m h
  · have f (k : Nat) (b : 0<k) (c : k<length m) : a k=
        bitAt p (Residue.read m (owner m h t j))
          (decide (h<x+owner m h t j/(m+1)/width h))
          (decide (h<y+owner m h t j/(m+1)%width h)) (k-1) := by
      rw [g k c];simp only [unitAt,if_pos u,if_neg (show k≠0 by omega),circuit_out]
    have e' : a 0=true := by simpa [unitAt,u,fixed,Cell.out] using e
    by_cases b : r<4
    · simp [scatter,e',b,Triple.unitAt,u,Triple.fixed,Triple.Lane.out]
    have c : a 1=decide (h<x+owner m h t j/(m+1)/width h) := f 1 (by omega) (by omega)
    have w : a 2=decide (h<y+owner m h t j/(m+1)%width h) := f 2 (by omega) (by omega)
    rw [scatter,if_pos e',if_neg b,c,w,f _ (by omega) (by unfold length;unfold Triple.length at l;omega)]
    simp only [Triple.unitAt,if_pos u,if_neg b,candidate _ _ _ _ _ (Nat.mod_lt _ (by decide))]
  have f (k : Nat) (c : k<length m) : a k=Triple.clock m h t j k := by
    rw [g k c];simp [unitAt,u,fixed,Cell.out]
  have z : a 0=false := f 0 (by omega)
  simp only [scatter,z,Bool.false_eq_true,if_false,Triple.unitAt,if_neg u]
  have d (b : Bool) : (Triple.fixed b).out=b := by cases b <;> rfl
  rw [d]
  split
  · exact f _ (by omega)
  rw [pad _ _ _ _ _ (by omega),f _ (by omega)]

end Rule30.Two.Grid.Mux
