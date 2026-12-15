import Rule30.DoubleTapeBranchSignal

/-! Each B-zero pulse is on carry digit four. Its raw value enables
a write into digit five on the very same orbit. At the same phase
the register admits readout at every finite width. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Direction
open Ruler
open Transit.Front (Rays sample find)

variable {x y : Row} {q r s u v d : Bool} {a : Nat → Int}

private theorem Pair.same (h : Pair x q r s u v) (k : Pair y q r s u v) :
    ∀ j≥184, x j=y j := by
  intro j hj
  by_cases big : 201≤j
  · exact (h.2.2 _ big).trans (k.2.2 _ big).symm
  let i := (j-184).toNat
  rw [show j=(201:Int)-↑(17:Nat)+i by unfold i;omega]
  exact (h.2.1 i (by unfold i;omega)).trans (k.2.1 i (by unfold i;omega)).symm

theorem Pair.positions (h : Pair x q r s u v) (g : Rays x 16160 a) :
    a 0=189 ∧ a 1=188 ∧ a 2=186 ∧ a 3=183 ∧ a 4=182 := by
  obtain ⟨f,i,j⟩ := h.high.positions g
  obtain ⟨p,b,_⟩ := h.eight
  have e : a 3=183 := by
    apply (g 3).unique
    refine ⟨?_,fun k hk => p.same h _ (by omega)⟩
    change cycle x 8 183≠x 183
    rw [b]
    cases x 183 <;> decide
  have z : a 4=182 := by
    have larger : a 4<a 3 := g.lower 3
    have smaller : 182≤a 4 := by
      apply Int.le_of_not_gt
      intro lt
      have eq : cycle x 16 182=x 182 := (g 4).2 _ lt
      rw [h.sixteen.2.2] at eq
      exact (show ∀ q : Bool, (!q)≠q by decide) _ eq
    omega
  exact ⟨f,i,j,e,z⟩

/-- The lower marker is on ray -2. B and the initial pulse target are
free inputs. None of the bits below them encodes a future test. -/
def machine (u v d : Bool) : Row :=
  clear (fun j => if j=182 then d else paired true true true u v j) (-2)

theorem machine.ready (u v d : Bool) :
    Pair (machine u v d) true true true u v ∧ machine u v d 183=true ∧
      machine u v d 182=d := by
  have h := paired.install true true true u v
  refine ⟨⟨h.1,?_,?_⟩,?_,?_⟩
  · intro i hi
    rw [machine,clear,if_neg (by omega),if_neg (by omega)]
    exact h.2.1 i hi
  · intro j hj
    rw [machine,clear,if_neg (by omega),if_neg (by omega)]
    exact h.2.2 _ hj
  · rw [machine,clear,if_neg (by decide),if_neg (by decide),paired,if_neg (by decide)]
    decide
  simp [machine,clear]

theorem machine.bank (u v d : Bool) : Bank (shift (machine u v d) (-202)) 0 := by
  refine (extended.bank true true true false true).copy ?_
  intro j hj
  unfold leftCell at hj
  rw [shift,shift,machine,extended,clear,clear]
  split
  · rfl
  rw [if_neg (by omega),paired,if_neg (by omega),input,if_neg (by omega)]

theorem machine.rays (u v d : Bool) :
    ∃ a, Rays (machine u v d) 16160 a := by
  let x := machine u v d
  have h := (machine.ready u v d).1
  have g := h.high
  have top (a b c : Bool) (i : Fin 11) :
      (word true (!a) (b ^^ a) (!(!a)) (c ^^ (a && !b))).testBit (4+i.val)=
      (word true a b (!a) c).testBit (4+i.val) := by
    cases a <;> cases b <;> cases c <;> decide +revert +kernel
  have ret : Returns (shift x (-202)) 392 (2020*8) := by
    intro j hj
    rw [move,shift,shift]
    by_cases big : 201≤j+ -202
    · exact (h.next.high.2.2 _ big).trans (g.2.2 _ big).symm
    let i : Fin 11 := ⟨(j-392).toNat,by omega⟩
    rw [show j+ -202=(186:Int)+↑(4+i.val:Nat) by dsimp [i];omega]
    exact (h.next.high.2.1 _ (by omega : 4+i.val<15)).trans
      ((top _ _ _ i).trans (g.2.1 _ (by omega)).symm)
  obtain ⟨b,f,_⟩ := carryRays (machine.bank u v d) ret (by decide)
  refine ⟨fun k => b k+ -202,?_⟩
  intro k
  have e := f k
  rw [move] at e
  refine ⟨e.1,?_⟩
  intro j hj
  change b k+ -202<j at hj
  have z := e.2 (j+202) (by omega)
  rw [shift,shift,show j+202+ -202=j by omega] at z
  exact z

def pulse (x : Row) (m : Nat) := frame (cycle x (16*m+1)) 24

theorem Pair.forward (h : Pair x true true true u v) (b : x 183=true)
    (g : Rays x 16160 a) (m : Nat) :
    let y := cycle x (16*m)
    let z := cycle x (16*m+1)
    second z=(second y+3)%4 ∧
    pulse x m 182=(y 182 ^^ decide (second z=0)) ∧
    pulse x (m+1) (a 5)=(pulse x m (a 5) ^^ (pulse x m 182 ^^ bias x 16160 a 4 16184)) := by
  obtain ⟨_,_,_,_,dec,_,_,_,_,test,_⟩ := h.sequence b m
  obtain ⟨_,_,_,_,fifth⟩ := h.positions g
  have tap (n k : Nat) : sample x 16160 a 4 16184 n k=pulse x n (a (4+k)) := by
    rw [sample,pulse,cycle,←add,show 16184+16160*2^4*n=16160*(16*n+1)+24 by omega]
  have e := (carry g 4 16184 m).2
  rw [tap,tap,tap,show 4+0=4 by decide,fifth] at e
  exact ⟨dec,test,e⟩

/-- The decrement, its zero pulse, the subsequent lower write and an
arbitrary-width readout of the block index all use one initial row. -/
theorem cascade (u v d : Bool) :
    let x := machine u v d
    ∃ a, Rays x 16160 a ∧ a 0=189 ∧ a 1=188 ∧ a 2=186 ∧ a 3=183 ∧ a 4=182 ∧
    ∀ m, let y := cycle x (16*m)
         let z := cycle x (16*m+1)
         second z=(second y+3)%4 ∧
         pulse x m 182=(y 182 ^^ decide (second z=0)) ∧
         pulse x (m+1) (a 5)=(pulse x m (a 5) ^^ (pulse x m 182 ^^ bias x 16160 a 4 16184)) ∧
         ∀ width, find x 16160 a 4 16184 (sample x 16160 a 4 16184 m) width=m%2^width := by
  obtain ⟨h,b,_⟩ := machine.ready u v d
  obtain ⟨a,g⟩ := machine.rays u v d
  obtain ⟨i,j,k,l,f⟩ := h.positions g
  refine ⟨a,g,i,j,k,l,f,?_⟩
  intro m
  obtain ⟨p,q,r⟩ := h.forward b g m
  refine ⟨p,q,r,?_⟩
  intro width
  apply g.unique (Nat.mod_lt m (Nat.two_pow_pos width))
  intro t ht
  have e := g.periodic 4 16184 (m%2^width) width (m/2^width) t ht
  rw [Nat.mod_add_div] at e
  exact e.symm

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Direction
