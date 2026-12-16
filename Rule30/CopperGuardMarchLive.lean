import Rule30.CopperGuardMarch

/-!
The short tape drains after an unbounded number of further commands.
The long tape always has a one scheduled for phase zero. Every such
consumption writes six fresh ones, so at least one is again scheduled.
-/
namespace Rule30.Copper.GuardMarch
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)

theorem transition (n : Nat) (b : Bool) (i j : Nat) :
    current n b (i+j)=Siren.after (current n b i) j := plus _ i j

theorem before {n : Nat} {b : Bool} {k : Nat} (a : ¬CTS.halted (current n b k)) :
    live program (input n b) (k+1) := by
  intro i h e
  change CTS.halted (current n b i) at e
  apply a
  rw [show k=i+(k-i) by omega,transition,Siren.freeze e]
  exact e

theorem churn (u : Word) :
    Siren.after (cfg 0 (false::true::false::true::false::true::u)) 6=
      cfg 0 (u++[false,true]) := by
  simp [Siren.after,iterateSource,cfg,CTS.next,program,show (3:Fin 6).val=3 from rfl,show (4:Fin 6).val=4 from rfl,
    show (5:Fin 6).val=5 from rfl]

theorem clear (n : Nat) :
    Siren.after (cfg 0 (pairs (2*n+1))) (6*n)=cfg 0 [false,true] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ 6,Nat.add_comm _ 6,Siren.add,
      show 2*(n+1)+1=2*n+1+1+1 by omega,pairs,pairs,pairs,churn,snoc]
    exact ih

theorem closed (n : Nat) :
    current n false (count n+6*n)=cfg 0 [false,true] := by
  rw [transition,generated]
  exact clear n

theorem empty (n : Nat) : CTS.halted (current n false (finish n)) := by
  rw [finish,transition,closed]
  rfl

theorem active (n : Nat) : live program (input n false) (finish n) := by
  refine before (k:=count n+6*n+1) ?_
  rw [transition,closed]
  exact List.cons_ne_nil _ _

def safe (c : CTS.Config program) :=
  ∃ u v : Word, c.tape=u++true::v ∧ (c.phase.val+u.length)%6=0

theorem carries {c : CTS.Config program} (a : safe c) : safe (CTS.next c) := by
  obtain ⟨u,v,h,e⟩ := a
  cases c with
  | mk p w =>
    change w=u++true::v at h
    subst w
    change (p.val+u.length)%6=0 at e
    cases u with
    | nil =>
      have f : p.val=0 := by
        have z : p.val<6 := p.isLt
        simp only [List.length_nil] at e
        omega
      let k := 5-v.length%6
      have d : ∀ j : Fin 6, List.replicate 6 true=
          List.replicate j.val true++true::List.replicate (5-j.val) true := by decide
      refine ⟨v++List.replicate k true,List.replicate (5-k) true,?_,?_⟩
      · change v++program.rules p=_
        rw [show program.rules p=List.replicate 6 true by simp [program,f],
          d ⟨k,by unfold k;omega⟩,List.append_assoc]
      change ((p.val+1)%6+(v++List.replicate k true).length)%6=0
      simp only [List.length_append,List.length_replicate,k]
      omega
    | cons x u =>
      refine ⟨u,v++(if x then program.rules p else []),?_,?_⟩
      · cases x <;> simp [CTS.next]
      change ((p.val+1)%6+u.length)%6=0
      rw [List.length_cons] at e
      omega

theorem safeAt (n i : Nat) : safe (current n true (count n+i)) := by
  induction i with
  | zero =>
    rw [Nat.add_zero,generated]
    exact ⟨[],_,rfl,rfl⟩
  | succ i ih =>
    rw [←Nat.add_assoc,transition]
    exact carries ih

theorem stays (n i : Nat) : ¬CTS.halted (current n true i) := by
  by_cases h : i<count n
  · have g : ¬CTS.halted (current n true (count n)) := by
      rw [generated]; exact List.cons_ne_nil _ _
    exact before g i (by omega)
  rw [show i=count n+(i-count n) by omega]
  obtain ⟨u,v,e,_⟩ := safeAt n (i-count n)
  simp [CTS.halted,e]

theorem lives (n : Nat) (b : Bool) (i : Nat) (a : b=true ∨ i≤finish n) :
    live program (input n b) i := by
  cases b
  · exact fun j h => active n j (by simp at a;omega)
  exact fun j _ => stays n j

theorem stops (n : Nat) (b : Bool) :
    Halts CTS.next CTS.halted (CTS.initial program (input n b)) ↔ b=false := by
  cases b
  · exact iff_of_true ⟨_,empty n⟩ rfl
  exact iff_of_false (fun ⟨j,h⟩ => stays n j h) (by decide)

end Rule30.Copper.GuardMarch
