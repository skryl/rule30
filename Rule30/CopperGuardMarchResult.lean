import Rule30.CopperGuardMarchExact

/-!
The moving binary execution and the fixed detector are on one
autonomous orbit. This is an infinite restricted input family
for one six-rule program. No criterion is asserted for other inputs.
-/
namespace Rule30.Copper.GuardMarch
open Rotor.Front.Pair.Compass
open Queue.Flare.Focus.Path (successor live)
open Queue.Binary (State parse)
open Watched (alarm)

def reads (n : Nat) (b : Bool) (i : Nat) :=
  let c := sender n b
  let s := current n b i
  let t := stamp n b i
  State c s t ∧ parse c 10 (c.row t) i s.tape=true

theorem genuine (n : Nat) (b : Bool) (i : Nat) (e : b=true ∨ i≤finish n) :
    reads n b i := by
  obtain ⟨a,v,l⟩ := Queue.Binary.reaches (c:=sender n b) rfl (lives n b i e)
  refine ⟨⟨_,a,v,l⟩,?_⟩
  have z := Queue.Binary.parsed _ v l i (current n b i).tape
  rw [show (Queue.Fast.raw program).length=10 by decide] at z
  exact z.mpr ⟨rfl,rfl⟩

def Rel (s : CTS.Config program) (x : Row) :=
  ∃ n b i, (b=true ∨ i≤finish n) ∧ reads n b i ∧
    s=current n b i ∧ x=run (start n b) (time n b i)

theorem continuing {n i : Nat} {b : Bool} (g : b=true ∨ i≤finish n)
    (h : ¬CTS.halted (current n b i)) : b=true ∨ i+1≤finish n := by
  cases b
  · have v : i≠finish n := by rintro rfl;exact h (empty n)
    simp at g;omega
  exact Or.inl rfl

def simulation : Simulation (@CTS.next program) CTS.halted alarm where
  Rel := Rel
  finish := by
    rintro _ _ ⟨n,b,i,g,_,rfl,rfl⟩ h
    cases b
    · have e : i=finish n := by
        have l : ¬i<finish n := fun e => active n i e h
        simp at g;omega
      rw [e]
      refine ⟨due n-time n false (finish n),?_⟩
      rw [←run_add,Nat.add_sub_of_le (timely n)]
      exact (firstReport n).1
    exact False.elim (stays n i h)
  advance := by
    rintro _ _ ⟨n,b,i,g,_,rfl,rfl⟩ h
    have e := continuing g h
    obtain ⟨_,_,k,p,_,u,_⟩ := advance n b i (lives _ _ _ e)
    have m : time n b i+384*k=time n b (i+1) := by unfold time;rw [←Nat.mul_add,u]
    refine ⟨384*k,by omega,⟨n,b,i+1,e,genuine _ _ _ e,?_,?_⟩,?_⟩
    · rw [current,successor]
    · rw [←run_add,m]
    intro j l v
    rw [←run_add] at v
    cases b
    · have z := short n (i:=i+1) (by simp at e;omega)
      exact (firstReport n).2 _ (by omega) v
    exact never n _ v

theorem zero (n : Nat) (b : Bool) : time n b 0=0 := by
  change 384*(Queue.Binary.age 0 (input n b)-Queue.Binary.age 0 (input n b))=0
  rw [Nat.sub_self,Nat.mul_zero]

theorem begins (n : Nat) (b : Bool) :
    simulation.Rel (CTS.initial program (input n b)) (encoding.row (input n b)) := by
  have g : b=true ∨ 0≤finish n := Or.inr (Nat.zero_le _)
  refine ⟨n,b,0,g,genuine _ _ _ g,rfl,?_⟩
  rw [installed,zero]
  rfl

theorem correct (n : Nat) (b : Bool) :
    Halts CTS.next CTS.halted (CTS.initial program (input n b)) ↔
    alarm.eventually (encoding.row (input n b)) := simulation.correct (begins n b)

theorem result (m : Nat) (a : 0<m) (b : Bool) :
    let n := 7*m
    let x := encoding.row (input n b)
    let t := time n false (finish n)
    time n b (count n)=tick n ∧
    (current n b (count n)).tape=produced n b ∧
    reads n b (count n) ∧ run x (tick n) (origin n)=b ∧
    Copper.flip (run x (tick n)) (origin n)=run (encoding.row (input n (!b))) (tick n) ∧
    (alarm.eventually x ↔ Halts CTS.next CTS.halted (CTS.initial program (input n b))) ∧
    (alarm.fires (run x t) ↔ b=false) ∧
    (∀ j<t, ¬alarm.fires (run x j)) ∧
    (b=true → ∀ j, ¬alarm.fires (run x j)) := by
  dsimp only
  refine ⟨?_,?_,genuine _ _ _ (Or.inr (by unfold finish;omega)),?_,?_,(correct _ _).symm,?_,?_,?_⟩
  · rw [time,sync];rfl
  · rw [generated];rfl
  · rw [installed,capture]
  · rw [installed,installed,single]
  · rw [installed,←simultaneous m a]
    cases b
    · exact iff_of_true (firstReport _).1 rfl
    exact iff_of_false (never _ _) (by decide)
  · rw [installed,←simultaneous m a]
    cases b
    · exact (firstReport _).2
    exact fun j _ => never _ j
  rintro rfl
  rw [installed]
  exact never _

end Rule30.Copper.GuardMarch
