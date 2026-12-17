import Rule30.BobbinLanesCapacity

/-!
An alarm discrepancy between valid preparations sharing the
initial packet requires a western discrepancy on a specific ray.
The first differing ray must precede the report by a fixed margin.
A one-cell edit between valid preparations cannot change the packet.
-/
namespace Rule30.ForwardLoom.Bobbin.Lanes
open HiddenTile.Holly
open HiddenTile.Holly.Home
open HiddenTile.Holly.Home.Four
open HiddenTile.Holly.Home.Four.Station
set_option Elab.async false
set_option maxRecDepth 5500
set_option maxHeartbeats 550000

variable {x y : Row} {p q : Program} {n m k : Nat} {i s : Value}

theorem mismatch (l : p (n+k)≠q (m+k)) :
    ∃ j≤k,Common p q n m j ∧ p (n+j)≠q (m+j) := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases h : ∃ a<k,p (n+a)≠q (m+a)
    · obtain ⟨a,d,b⟩ := h
      obtain ⟨j,e,u,v⟩ := ih a d b
      exact ⟨j,by omega,u,v⟩
    refine ⟨k,by omega,?_,l⟩
    exact fun a d => Decidable.byContradiction fun b => h ⟨a,d,b⟩

theorem discrepancy (a : Station.Ready x p n i) (b : Station.Ready y q m i)
    {t : Nat} (u : detector.fires (run x t)) (v : ¬detector.fires (run y t)) :
    ∃ j,x (pole j)≠y (pole j) ∧ (∀ r,pole j<r → r<0 → x r=y r) ∧
      bit x j≠bit y j ∧ (t:Int)≥78252-pole j := by
  obtain ⟨k,e,h⟩ := (atTick a _).mp u
  have d : ¬Over q m i k := fun l => v ((atTick b _).mpr ⟨_,e,l⟩)
  rcases h with z|z|⟨w,r,l,f⟩
  · exact False.elim (d (.inl z))
  · exact False.elim (d (.inr (.inl z)))
  have z : p (n+r)≠q (m+r) := by
    intro h
    exact d (.inr (.inr ⟨w,r,l,by rw [Hit,←h];exact f⟩))
  obtain ⟨j,g,o,c⟩ := mismatch z
  obtain ⟨left,right⟩ := firstDifference a b o c
  refine ⟨j,left,right,?_,?_⟩
  · simp only [operation a,operation b]
    simpa using c
  unfold pole extent anchor period at *
  omega

private theorem separated (i s : Value) (a : Fin 11) :
    (∀ b : Fin 11,b.val≠a.val → b.val<width (entry i) → b.val<width (entry s) →
      (data (entry i)).testBit b.val=(data (entry s)).testBit b.val) → i=s := by
  decide +revert +kernel

theorem fixedPacket (a : Station.Ready x p n i) (b : Station.Ready y q m s)
    {j : Int} (e : ∀ z,z≠j → x z=y z) : i=s := by
  apply separated i s ⟨j.toNat%11,by omega⟩
  intro d u l h
  rw [a.word _ l,b.word _ h]
  change d.val≠j.toNat%11 at u
  exact e _ (by omega)

theorem singleSite (a : Station.Ready x p n i) (b : Station.Ready y q m s)
    {j : Int} (e : ∀ z,z≠j → x z=y z)
    {t : Nat} (u : detector.fires (run x t)) (v : ¬detector.fires (run y t)) :
    (∃ k,j=pole k) ∧ (t:Int)≥78252-j := by
  have z := fixedPacket a b e
  subst s
  obtain ⟨k,l,_,_,d⟩ := discrepancy a b u v
  have f : pole k=j := Decidable.byContradiction fun h => l (e _ h)
  exact ⟨⟨k,f.symm⟩,by omega⟩

end Rule30.ForwardLoom.Bobbin.Lanes
