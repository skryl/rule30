import Rule30.BlankCodeBasic

/-!
A legal row may start its block grid at any integer offset. The first
high site normalizes that offset. When two aligned rows first differ,
they cannot both have a high immediately to the east of that difference.
-/
namespace Rule30.BlankCode

variable {m n t : Nat} {w x y : Row} {b d : Int}

def Tiled (m : Nat) (w x : Row) :=
  ∃ (s : Int) (z : Row), ∀ i, x i=code m w z (i-s)

theorem Tiled.shift {x : Row} (a : Tiled m w x) (u : Int) :
    Tiled m w (fun i => x (i-u)) := by
  obtain ⟨s,z,p⟩ := a
  exact ⟨s+u,z,fun i => by dsimp only;rw [p,show i-u-s=i-(s+u) by omega]⟩

theorem First.align (f : First m w d) (a : Tiled m w x) (e : Center.Edge x b) :
    ∃ z : Row, ∀ i, x i=code m w z (i-b+d) := by
  obtain ⟨s,y,q⟩ := a
  have l := f.lo
  have r := f.hi
  let k := (b-s)/↑m
  let u := (b-s)%↑m
  have ul : 0≤u := Int.emod_nonneg _ (by omega)
  have ur : u<↑m := Int.emod_lt_of_pos _ (by omega)
  have loc : k*↑m+u=b-s := by rw [Int.mul_comm]; exact Int.ediv_add_emod _ _
  have g := e.1
  rw [q,←loc,place w y _ ul ur,Bool.and_eq_true] at g
  have eq : d=u := by
    by_cases t : u<d
    · have p := g.2
      rw [f.off _ ul t] at p
      contradiction
    by_cases t' : d<u
    · have p := e.2 (k*↑m+d+s) (by omega)
      rw [q,Int.add_sub_cancel,place w y _ l r,g.1,f.on] at p
      contradiction
    omega
  refine ⟨fun i => y (i+k),fun i => ?_⟩
  rw [q,←shifted _ _ (by omega)]
  congr 1;omega

theorem forbid (wide : 2≤m) (w x y : Row) (j : Int)
    (past : ∀i, i<j → code m w x i=code m w y i)
    (different : code m w x j ≠ code m w y j)
    (left : code m w x (j+1)=true) (right : code m w y (j+1)=true) : False := by
  let k := j/↑m
  let u := j%↑m
  have l : 0≤u := Int.emod_nonneg _ (by omega)
  have r : u<↑m := Int.emod_lt_of_pos _ (by omega)
  have loc : k*↑m+u=j := by rw [Int.mul_comm]; exact Int.ediv_add_emod _ _
  have diff : x k ≠ y k := by
    intro e
    rw [←loc,place w x _ l r,place w y _ l r,e] at different
    contradiction
  by_cases h : u+1<↑m
  · rw [show j+1=k*↑m+(u+1) by omega,place w x _ (by omega) h,Bool.and_eq_true] at left
    rw [show j+1=k*↑m+(u+1) by omega,place w y _ (by omega) h,Bool.and_eq_true] at right
    exact diff (left.1.trans right.1.symm)
  have p := past (k*↑m+0) (by omega)
  rw [show j+1=(k+1)*↑m+0 by rw [Int.add_mul,Int.one_mul];omega,
      place w x _ (by omega) (by omega),Bool.and_eq_true] at left
  rw [place w x _ (by omega) (by omega),place w y _ (by omega) (by omega),
    left.2,Bool.and_true,Bool.and_true] at p
  exact diff p

theorem blocked (wide : 2≤m) (f : First m w d) (u : Tiled m w x) (v : Tiled m w y)
    (a : Center.Edge x b) (c : Center.Edge y b) (j : Int)
    (past : ∀ i, i<j → x i=y i) (diff : x j ≠ y j)
    (first : x (j+1)=true) (last : y (j+1)=true) : False := by
  obtain ⟨r,g⟩ := f.align u a
  obtain ⟨s,q⟩ := f.align v c
  apply forbid wide w r s (j-b+d)
  · intro i l
    have e := past (i+b-d) (by omega)
    rwa [g,q,show i+b-d-b+d=i by omega] at e
  · rwa [g,q] at diff
  · rwa [g,show j+1-b+d=j-b+d+1 by omega] at first
  · rwa [q,show j+1-b+d=j-b+d+1 by omega] at last

end Rule30.BlankCode
