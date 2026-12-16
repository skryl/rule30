import Rule30.CopperPadEncode

/-! A simulation up to the first marked command on this restricted
input family. Its times and reads are the actual Binary ones. -/
namespace Rule30.Copper.Pad
open Rotor.Front.Pair.Compass
open Queue.Binary (elapsed)
open Queue.Flare.Focus.Path (live state successor)

def time (n : Nat) (b : Bool) := elapsed program (input n b)

def Rel (s : CTS.Config program) (x : Row) :=
  ∃ n b i, (b=false ∨ i≤1) ∧ s=current n b i ∧ x=run (start n b) (time n b i)

variable {n i : Nat} {b : Bool}

theorem initialTime (n : Nat) (b : Bool) : time n b 0=0 := by
  change Queue.Binary.age 0 (input n b)-Queue.Binary.age 0 (input n b)=0
  omega

theorem initialClear (n : Nat) (b : Bool) : ¬target.marked (current n b 0) :=
  fun e => (by decide : (0:Nat)≠1) (congrArg Fin.val e.1)

theorem available (l : b=false ∨ i≤1) : live program (input n b) (i+1) := by
  rcases l with rfl|e
  · exact fun j _ => (continuing n j).1
  exact fun j u => activeSource n b j (by omega)

theorem launch (l : b=false ∨ i≤1) :
    let q := sender n b
    let t := time n b i
    let s := current n b i
    Queue.Binary.State q s t ∧ Queue.Binary.parse q 3 (q.row t) i s.tape=true ∧
    ∃ k,0<k ∧ (∀d,Queue.Binary.Move q [2,1] (q.row t) d ↔ d=k) ∧
      t+k=time n b (i+1) ∧ Queue.Binary.State q (CTS.next s) (t+k) :=
  advance n b i (available l)

def simulation : Simulation CTS.next target.marked detector where
  Rel := Rel
  finish := by
    rintro _ _ ⟨n,b,i,h,rfl,rfl⟩ m
    cases b with
    | false => exact False.elim ((continuing n i).2 m)
    | true =>
      have f : i=1 := by
        by_cases v : i=0
        · subst i;exact False.elim (initialClear n true m)
        simp at h;omega
      refine ⟨72,(detects _).mpr ?_⟩
      rw [←run_add,f,time,timing]
      exact (ringing n).1
  advance := by
    rintro _ _ ⟨n,b,i,h,rfl,rfl⟩ m
    obtain ⟨_,_,k,p,_,e,_⟩ := launch (n:=n) h
    have y : b=false ∨ i=0 := by
      rcases h with z|l
      · exact Or.inl z
      by_cases u : i=0
      · exact Or.inr u
      rw [show i=1 by omega,atHead] at m
      exact Or.inl (Bool.eq_false_iff.mpr m)
    refine ⟨k,p,⟨n,b,i+1,y.imp_right (by omega),?_,?_⟩,?_⟩
    · rw [current,successor]
    · rw [←run_add,e]
    intro j l a
    rw [←run_add] at a
    have f := (detects _).mp a
    rcases y with rfl|rfl
    · exact silent n _ f
    change time n b 0+k=elapsed program (input n b) 1 at e
    rw [timing] at e
    exact noEarly n b _ (by omega) f

theorem begins (n : Nat) (b : Bool) :
    simulation.Rel (first (input n b)) (encoding.row (input n b)) :=
  ⟨n,b,0,Or.inr (by decide),rfl,by rw [initialTime,installed];rfl⟩

end Rule30.Copper.Pad
