import Rule30.BlankCodeIrregular

/-!
Two exceptional rows really do split into disjoint pairs of highs.
Positions are relative to the leftmost occupied cell.
-/
namespace Rule30.BlankCode

variable {m n t : Nat} {w x y : Row} {b d : Int}

variable {s : Row} {c i : Int} {h u v : Nat}
open Center
open Center.Reverse (word short)

variable {S : Int → Prop} {r l : Int}

def mask (z : Nat) (i : Int) := ∃j : Fin 15, i=↑j.val ∧ z.testBit j.val=true

def validMask (z t : Nat) : Prop :=
  z.testBit 0=true ∧
  (∀j : Fin 15, z.testBit j.val=true →
    z.testBit (j.val+1)=false ∧ Counter.read t j.val=true ∧ Counter.read t (j.val+1)=true) ∧
  (∀j : Fin 15, Counter.read t j.val=true →
    ¬∀i : Fin 15,¬(z.testBit i.val=true ∧ (j.val=i.val ∨ j.val=i.val+1)))

theorem pairs {z : Nat} (l : t≤7) (v : validMask z t) :
    Copies 2 (run Counter.one t) (0-↑t) (mask z) := by
  have f : Whole Counter.one 0 0 :=
    ⟨Center.single,by decide,fun i l => decide_eq_false (by omega)⟩
  have w := f.after t
  have hit {i : Int} (h : mask z i) :
      run Counter.one t (0-↑t+i)=true ∧ run Counter.one t (0-↑t+(i+1))=true := by
    obtain ⟨j,rfl,d⟩ := h
    obtain ⟨_,a,r⟩ := v.2.1 _ d
    rw [read_one] at a r
    rw [Int.natCast_add,Int.natCast_one] at r
    exact ⟨a,r⟩
  refine ⟨⟨0,rfl,v.1⟩,?_,?_,?_⟩
  · rintro i j ⟨u,rfl,g⟩ ⟨k,rfl,d⟩ s
    have e := (v.2.1 _ g).1
    have ne : k.val≠u.val+1 := by intro h;rw [h,e] at d;contradiction
    omega
  · intro i a j lo hi
    have r := hit a
    have m := hit (i:=0) ⟨0,rfl,v.1⟩
    simp only [Int.add_zero,Int.zero_add] at m
    rw [Bool.true_and]
    rcases show j=0 ∨ j=1 by omega with rfl|rfl
    · rw [Int.add_zero,Int.add_zero,r.1,m.1]
    rw [Int.add_assoc,r.2,m.2]
  intro r a
  have lo : 0≤r := by
    by_cases h : r<0
    · rw [w.first.2 _ (by omega)] at a;contradiction
    omega
  have hi : r<15 := by
    by_cases h : 15≤r
    · rw [w.ends _ (by omega)] at a;contradiction
    omega
  let j : Fin 15 := ⟨r.toNat,by omega⟩
  have e : r=↑j.val := by unfold j;dsimp;omega
  apply Classical.byContradiction
  intro no
  apply v.2.2 j (by rw [read_one,←e];exact a)
  rintro u ⟨g,d⟩
  exact no ⟨_,⟨u,rfl,g⟩,by omega,by omega⟩

theorem thirdPairs : Copies 2 (run Counter.one 3) (0-↑(3:Nat)) (mask 41) :=
  pairs (by decide) (by unfold validMask;decide +kernel)

theorem seventhPairs : Copies 2 (run Counter.one 7) (0-↑(7:Nat)) (mask 10793) :=
  pairs (by decide) (by unfold validMask;decide +kernel)

end Rule30.BlankCode
