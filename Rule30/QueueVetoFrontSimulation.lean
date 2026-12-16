import Rule30.QueueVetoFrontCode

/-! The simulated stopping predicate is ordinary empty tape.
No activation case or delay appears in the detector. -/
namespace Rule30.QueueVeto.Frontier
open Rotor.Front.Pair.Compass hiding bit
open Queue.Tower.Sentry.Canal hiding first
open Queue.Fast (Clock Top)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age elapsed body parse State Move)
open Ruler (frame)
open Pulse (Word)
open Copper.Pad (program first second)
open CyclicScan
open Parity (bit odd total)
open Repetition

variable (p : Route) (w : Word) (b : Bool)

def Valid (i : Nat) := bit w b=true ∨ i≤command w.length+1
def Reads (i : Nat) :=
  let c := sender p w b
  let s := current w b i
  let t := time w b i
  State c s t ∧ parse c 3 (c.row t) i s.tape=true

theorem lives (i : Nat) (h : Valid w b i) : live program (data w b) i := by
  intro j l
  rcases h with g|g
  · exact productive w b g _
  exact alive w b j (by omega)

theorem parsed (i : Nat) (h : Valid w b i) : Reads p w b i := by
  obtain ⟨q,e,l⟩ := Queue.Binary.reaches (c:=sender p w b) rfl (lives w b i h)
  refine ⟨⟨_,q,e,l⟩,?_⟩
  have z := Queue.Binary.parsed _ e l i (current w b i).tape
  rw [show (Queue.Fast.raw program).length=3 by decide] at z
  exact z.mpr ⟨rfl,rfl⟩

theorem within (i : Nat) (h : Valid w b i) (a : bit w b=false) :
    time w b i<report p w b := by
  have g : time w b i≤time w b (command w.length+1) := by
    rw [Valid,a] at h
    rcases Nat.eq_or_lt_of_le (show i≤command w.length+1 by simp at h;exact h) with rfl|r
    · exact Nat.le_refl _
    exact Nat.le_of_lt (Queue.Binary.earlier (table p w b) rfl (alive w b) r)
  exact Nat.lt_trans (Nat.lt_of_le_of_lt g ((p w b).afterStop a)) (spare p w b)

theorem continuing (i : Nat) (g : Valid w b i) (h : ¬CTS.halted (current w b i)) :
    Valid w b (i+1) := by
  cases q : bit w b
  · have r : i≠command w.length+1 := by intro e;rw [e] at h;exact h (drain w b q)
    rw [Valid,q] at g
    simp at g
    exact Or.inr (by omega)
  exact Or.inl q

def Rel (s : CTS.Config program) (x : Row) :=
  ∃ w b i, Valid w b i ∧ Reads p w b i ∧ s=current w b i ∧ x=run (start p w b) (time w b i)

def simulation : Simulation (@CTS.next program) CTS.halted Watched.alarm where
  Rel := Rel p
  finish := by
    intro s x rel h
    obtain ⟨w,b,i,l,_,u,f⟩ := rel
    rw [u] at h
    cases a : bit w b
    · have r := within p w b i l a
      refine ⟨report p w b-time w b i,?_⟩
      rw [f,←run_add,Nat.add_sub_of_le (Nat.le_of_lt r)]
      exact (rings p w b a).1
    exact False.elim (productive w b a i h)
  advance := by
    intro s x rel h
    obtain ⟨w,b,i,l,_,u,f⟩ := rel
    rw [u] at h
    have a := continuing w b i l h
    obtain ⟨_,_,j,m,_,e,_⟩ := move p w b i (lives w b _ a)
    refine ⟨j,m,⟨w,b,i+1,a,parsed p w b _ a,?_,?_⟩,?_⟩
    · rw [u,current,successor]
    · rw [f,←run_add,e]
    intro v g z
    rw [f,←run_add] at z
    cases r : bit w b
    · have t := within p w b _ a r
      exact (rings p w b r).2 _ (by omega) z
    exact quiet p w b r _ z

theorem begins : (simulation p).Rel (first (data w b)) ((encoding p).row (b::w)) := by
  have h : time w b 0=0 := Nat.sub_self _
  have l : Valid w b 0 := Or.inr (by omega)
  exact ⟨w,b,0,l,parsed p w b 0 l,rfl,by rw [encoded,h,run];rfl⟩

theorem correct : Halts CTS.next CTS.halted (first (data w b)) ↔
    Watched.alarm.eventually ((encoding p).row (b::w)) :=
  (simulation p).correct (begins p w b)

theorem decision (u : Word) :
    let x := (encoding p).row u
    let s := first (data u.tail (u.headD false))
    (Halts CTS.next CTS.halted s ↔ Watched.alarm.eventually x) ∧
    (Failed (run x) 0 ↔ Watched.alarm.eventually x) ∧
    (Watched.alarm.eventually x ↔ total u%2=0) := by
  have h : bit u.tail (u.headD false)=odd (total u) := by
    cases u
    · rfl
    exact Parity.xor _ _
  have g := correct p u.tail (u.headD false)
  rw [encoded,List.tail_cons,List.headD_cons] at g
  dsimp only
  rw [encoded]
  have s := (halting u.tail (u.headD false)).symm.trans g
  refine ⟨g,(heartbeat ..).trans s,s.symm.trans ?_⟩
  rw [h,odd,decide_eq_false_iff_not]
  omega

end Rule30.QueueVeto.Frontier
