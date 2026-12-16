import Rule30.CopperTwiceEncode

/-! The marked branch is followed through first mark. The
productive branch is followed forever. Every intervening delay
is the Binary delay multiplied by the common stride. -/
namespace Rule30.Copper.Twice
open Rotor.Front.Pair.Compass
open Queue.Flare.Focus.Path (live successor)
open Pad (detector)

def time (q : Setup) (b : Bool) (i : Nat) := q.stride*stamp q.m b i

def Rel (q : Setup) (s : CTS.Config (program q.m)) (x : Row) :=
  ∃ b i, (b=false ∨ i≤3) ∧ s=current q.m b i ∧ x=run (start q.wait b) (time q b i)

variable (q : Setup) {i : Nat} {b : Bool}

theorem initialTime (b : Bool) : time q b 0=0 := by
  change q.stride*(Queue.Binary.age 0 (input b)-Queue.Binary.age 0 (input b))=0
  rw [Nat.sub_self,Nat.mul_zero]

theorem fourth : time q true 3=date q.wait := by
  rw [time,stamp,timer,q.atLaunch]

theorem available (l : b=false ∨ i≤3) : live (program q.m) (input b) (i+1) := by
  rcases l with rfl|e
  · exact fun j _ => (continuing q.m j).1
  exact fun j u => valid q.m b j (by omega)

theorem beforeFourth (l : i≤3) : time q true i ≤ date q.wait := by
  rw [←fourth]
  apply Nat.mul_le_mul_left
  rcases Nat.eq_or_lt_of_le l with rfl|e
  · exact Nat.le_refl _
  exact Nat.le_of_lt (Queue.Binary.earlier (loaded q true) rfl
    (show live (program q.m) (input true) 3 from fun j u => (before q.m true j u).1) e)

def simulation : Simulation CTS.next (target q.m).marked detector where
  Rel := Rel q
  finish := by
    rintro _ _ ⟨b,i,h,rfl,rfl⟩ m
    cases b with
    | false => exact False.elim ((continuing q.m i).2 m)
    | true =>
      have f : i=3 := by
        have z : ¬i<3 := fun l => (before q.m true i l).2 m
        simp at h;omega
      refine ⟨72,?_⟩
      rw [←run_add,f,fourth]
      exact (firstReport q.wait).1
  advance := by
    rintro _ _ ⟨b,i,h,rfl,rfl⟩ m
    obtain ⟨_,_,k,p,_,e,_⟩ := advance q b i (available q h)
    have y : b=false ∨ i<3 := by
      rcases h with z|l
      · exact Or.inl z
      rcases Nat.eq_or_lt_of_le l with rfl|e
      · cases b
        · exact Or.inl rfl
        exact False.elim (m (generatedMark q.m))
      exact Or.inr e
    have sm : 0<q.stride := by have := q.odd;omega
    have move : time q b i+q.stride*k=time q b (i+1) := by
      unfold time
      rw [←Nat.mul_add,e]
    refine ⟨q.stride*k,Nat.mul_pos sm p,⟨b,i+1,y.imp_right (by omega),?_,?_⟩,?_⟩
    · rw [current,successor]
    · rw [←run_add,move]
    intro j l a
    rw [←run_add] at a
    cases b with
    | false => exact quietAll q.wait _ a
    | true =>
      have u := beforeFourth q (i:=i+1) (by simp at y;omega)
      exact (firstReport q.wait).2 _ (by unfold report;omega) a

theorem begins (b : Bool) :
    (simulation q).Rel (first q.m (input b)) ((encoding q).row (input b)) :=
  ⟨b,0,Or.inr (by decide),rfl,by rw [initialTime,installed];rfl⟩

end Rule30.Copper.Twice
