import Rule30.TwoRayGate

/-!
The selector occurs naturally in the single-marker orbit. Its three
input cells are independent carry rays. Three fixed spacer rays
suffice to place all other cells of the packet, except site 6 whose
value has no effect on the output.
-/
namespace Rule30.Two.Ray
open Packet Ruler Transit.Post

private theorem cell (t i : Nat) :
    (evolve 512 t).testBit i=frame marker t (5+i) := by
  have init : Has marker 5 (i+1+2*t) 512 := by
    intro j _
    rw [show (512:Nat)=2^9 by decide,Nat.testBit_two_pow,marker]
    exact decide_eq_decide.mpr (by omega)
  have e := init.after (m:=i+1) t (Nat.le_refl _) i (by omega)
  rw [frame,show (5:Int)+↑i+↑t=5+↑t+↑i by omega]
  exact e

private theorem coordinate (k i : Nat) (l : i<9)
    (a : (evolve 512 (2^k)).testBit i=true)
    (b : ∀ j : Fin 10, i<j.val → (evolve 512 (2^k)).testBit j.val=decide (j.val=9)) :
    ray k=5+i := by
  apply Rightmost.unique (rays k)
  rw [Nat.one_mul]
  constructor
  · rw [← cell,a,marker,decide_eq_false (by omega)]
    decide
  intro j r
  by_cases hi : 14<j
  · rw [empty _ _ hi,marker,decide_eq_false (by omega)]
  obtain ⟨u,s,rfl⟩ : ∃ u : Nat, u<10 ∧ j=5+↑u := ⟨(j-5).toNat,by omega,by omega⟩
  rw [← cell,b ⟨u,s⟩ (by change i<u;omega),marker]
  exact decide_eq_decide.mpr (by simp;omega)

theorem positions : ray 3=8 ∧ ray 4=7 ∧ ray 5=5 :=
  ⟨coordinate 3 3 (by decide) (by decide +kernel) (by decide +kernel),
   coordinate 4 2 (by decide) (by decide +kernel) (by decide +kernel),
   coordinate 5 0 (by decide) (by decide +kernel) (by decide +kernel)⟩

private theorem packet : ∀ t : Fin 64, let a := evolve 512 t.val
    a.testBit 8=true → a.testBit 5=true → a.testBit 0=false →
    ∀ i : Fin 29, (word (a.testBit 6) (a.testBit 2) (a.testBit 3) (a.testBit 1)).testBit i.val=
      a.testBit i.val := by decide +kernel

def bank (t : Nat) := frame marker t

theorem block (t : Nat) (j : Int) (a : 5≤j) : bank t j=bank (t%64) j := by
  have e : ray 6<ray 5 := rays.lower 5
  rw [positions.2.2] at e
  have h := rays.right 6 (t%64) (t/64) (show ray 6<j by omega)
  rw [show t%64+1*2^6*(t/64)=t by omega] at h
  exact h

theorem gate (t : Nat) (a : bank t (ray 0)=true) (b : bank t (ray 2)=true)
    (c : bank t (ray 5)=false) :
    Gate (bank t) (bank t (ray 1)) (bank t (ray 4)) (bank t (ray 3)) := by
  have f (i : Nat) : bank t (5+i)=(evolve 512 (t%64)).testBit i :=
    (block t _ (by omega)).trans (cell _ _).symm
  rw [base.1] at a
  rw [base.2.2] at b
  rw [positions.2.2] at c
  have u := packet ⟨t%64,by omega⟩ ((f 8).symm.trans a) ((f 5).symm.trans b) ((f 0).symm.trans c)
  intro i l
  rw [base.2.1,positions.2.1,positions.1,f i]
  change (word (bank t (5+↑(6:Nat))) (bank t (5+↑(2:Nat)))
    (bank t (5+↑(3:Nat))) (bank t (5+↑(1:Nat)))).testBit i=_
  rw [f 6,f 2,f 3,f 1]
  exact u ⟨i,l⟩

end Rule30.Two.Ray
