import Rule30.QuickStopFreeMapBook
import Rule30.QuickStopFreeMapFixed

/-! A single eastern site switches the outcome on every
profile admitting both outcomes. The certified radius is
uniform even if later initial data are arbitrary. -/
namespace Rule30.Quick.Stop.Free.Port.Map
open Port.Queue (Stable)

variable {x : Row} {i : Nat}

theorem breakAt (a : Primed x) (l : i<1024) (g : switch i=true)
    (h : Upper x 104 (fill i (plus i))) : Loss x (11*index i+32) := by
  obtain ⟨_,m,c,e⟩ := positive ⟨i,l⟩ g
  dsimp only at m
  have u : Upper x (27+11*index i) (fill i (plus i)) := fun j r => h j (by omega)
  have f := a.positive u (by decide) c (by rw [e];decide)
  refine loss a f ?_
  rw [arrival,choice,delay,a.prefix u (by decide) c (Nat.le_refl _),e]
  omega

theorem stay (a : Primed x) (l : i<1024) (g : switch i=true)
    (h : Upper x 134 (fill i (minus i))) :
    Stable x ∧ Neutral (run x (11*steps i)) := by
  obtain ⟨_,m,c,v,e⟩ := negative ⟨i,l⟩ g
  dsimp only at m
  have u : Upper x (35+11*steps i) (fill i (minus i)) := fun j r => h j (by omega)
  obtain ⟨r,y,_⟩ := a.path u (by decide) c
  exact ⟨Port.Queue.quiet a u ⟨c,v,e⟩,r.neutral (i:=⟨_,v⟩) y e⟩

private theorem high (l : i<1024) (y j : Nat) :
    row i y (31+↑j)=y.testBit j := by
  rw [row,seedRow,show (31:Int)+↑j=1+↑(j+30:Nat) by omega,Decade.east,
    Nat.testBit_add,fill,Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt (short l),
    Nat.zero_add]

theorem adjacent (l : i<1024) :
    Rotor.Front.Pair.Compass.Queue.Flare.Copy.flip (row i (plus i)) (31+↑(offset i))=row i (minus i) := by
  funext j
  rw [Rotor.Front.Pair.Compass.Queue.Flare.Copy.flip]
  by_cases a : j≤0
  · obtain ⟨u,rfl⟩ : ∃ u : Nat,j= -↑u := ⟨(-j).toNat,by omega⟩
    rw [if_neg (by omega),(member _ _).1.1,(member _ _).1.1]
  by_cases b : j≤30
  · obtain ⟨u,rfl⟩ : ∃ u : Nat,j=1+↑u := ⟨(j-1).toNat,by omega⟩
    rw [if_neg (by omega),(member _ _).2 u (by omega),(member _ _).2 u (by omega)]
  obtain ⟨u,rfl⟩ : ∃ u : Nat,j=31+↑u := ⟨(j-31).toNat,by omega⟩
  rw [high l,high l,minus,Nat.testBit_xor,Nat.testBit_two_pow]
  by_cases e : u=offset i
  · subst u
    rw [if_pos rfl,decide_eq_true rfl,Bool.xor_true]
  rw [if_neg (by omega),decide_eq_false (by omega),Bool.xor_false]

theorem blank {y : Nat} (l : i<1024) (m : y<16384) (j : Int) (h : 44<j) :
    row i y j=false := by
  obtain ⟨u,rfl⟩ : ∃ u : Nat,j=31+↑u := ⟨(j-31).toNat,by omega⟩
  rw [high l]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show y<2^14 from m)
    (Nat.pow_le_pow_right (by decide) (by omega)))

theorem pair (l : i<1024) (g : switch i=true) :
    ∃ x y : Row,∃ j : Int,∃ t : Nat,Profile x i ∧ Profile y i ∧ 31≤j ∧ j≤44 ∧
      (∀ k>44,x k=false ∧ y k=false) ∧
      Rotor.Front.Pair.Compass.Queue.Flare.Copy.flip x j=y ∧
      t≤109 ∧ Loss x t ∧ Stable y := by
  obtain ⟨p,m,_⟩ := positive ⟨i,l⟩ g
  dsimp only at p m
  have f := (negative ⟨i,l⟩ g).1
  refine ⟨row i (plus i),row i (minus i),31+↑(offset i),11*index i+32,
    member _ _,member _ _,by omega,by omega,?_,adjacent l,by omega,
    breakAt (member _ _).1 l g (east _ _),(stay (member _ _).1 l g (east _ _)).1⟩
  exact fun k h => ⟨blank (y:=plus i) l (Nat.mod_lt _ (by decide)) _ h,blank l f _ h⟩

theorem sharp :
    Loss (row 960 38) 109 ∧ Stable (row 960 34) ∧
    Rotor.Front.Pair.Compass.Queue.Flare.Copy.flip (row 960 38) 33=row 960 34 := by
  have l : 960<1024 := by decide
  have g : switch 960=true := by decide +kernel
  exact ⟨breakAt (member _ _).1 l g (east _ _),
    (stay (member _ _).1 l g (east _ _)).1,adjacent l⟩

end Rule30.Quick.Stop.Free.Port.Map
