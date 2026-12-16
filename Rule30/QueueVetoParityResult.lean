import Rule30.QueueVetoParityInput

/-! Every accepted label, every real command, both outcomes.
The source program here recognizes a parity language. The
initializer still knows the relevant rank and reserves one
late contact. No unknown-time trigger follows. -/
namespace Rule30.QueueVeto.Parity
open Rotor.Front.Pair.Compass
open Queue.Tower.Sentry.Canal hiding first
open Queue.Fast (Clock Top)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age elapsed body parse State Move)
open Ruler (frame)
open Pulse (Word)
open Copper.Pad (program first second)
open Repetition

variable (w : Word) (b : Bool)

def Valid (i : Nat) := bit w b=true ∨ i≤finish w.length+1
def Reads (i : Nat) :=
  let c := sender w b
  let s := current w b i
  let t := time w b i
  State c s t ∧ parse c 3 (c.row t) i s.tape=true

theorem lives (i : Nat) (h : Valid w b i) : live program (input w b) i := by
  intro j l
  rcases h with g|g
  · exact productive w b g _
  exact alive w b j (by omega)

theorem genuine (i : Nat) (h : Valid w b i) : Reads w b i := by
  obtain ⟨q,e,l⟩ := Queue.Binary.reaches (c:=sender w b) rfl (lives w b i h)
  refine ⟨⟨_,q,e,l⟩,?_⟩
  have z := Queue.Binary.parsed _ e l i (current w b i).tape
  rw [show (Queue.Fast.raw program).length=3 by decide] at z
  exact z.mpr ⟨rfl,rfl⟩

theorem within (i : Nat) (h : Valid w b i) (a : bit w b=false) :
    physical w b i<due w b := by
  have g : physical w b i≤physical w b (finish w.length+1) := by
    rw [Valid,a] at h
    rcases Nat.eq_or_lt_of_le (show i≤finish w.length+1 by simp at h;exact h) with rfl|r
    · exact Nat.le_refl _
    exact Nat.mul_le_mul_left _ (Nat.le_of_lt
      (Queue.Binary.earlier (loaded w b) rfl (alive w b) r))
  exact Nat.lt_trans (Nat.lt_of_le_of_lt g (early w b a)) (pad w b)

theorem continuing (i : Nat) (g : Valid w b i) (h : ¬CTS.halted (current w b i)) :
    Valid w b (i+1) := by
  cases q : bit w b
  · have r : i≠finish w.length+1 := by intro e;rw [e] at h;exact h (drain w b q)
    rw [Valid,q] at g
    simp at g
    exact Or.inr (by omega)
  exact Or.inl q

def Rel (s : CTS.Config program) (x : Row) :=
  ∃ w b i, Valid w b i ∧ Reads w b i ∧ s=current w b i ∧ x=run (start w b) (physical w b i)

def simulation : Simulation (@CTS.next program) CTS.halted Watched.alarm where
  Rel := Rel
  finish := by
    intro s x rel h
    obtain ⟨w,b,i,l,_,p,f⟩ := rel
    rw [p] at h
    cases a : bit w b
    · have r := within w b i l a
      refine ⟨due w b-physical w b i,?_⟩
      rw [f,←run_add,Nat.add_sub_of_le (Nat.le_of_lt r)]
      exact (rings w b a).1
    exact False.elim (productive w b a i h)
  advance := by
    intro s x rel h
    obtain ⟨w,b,i,l,_,p,f⟩ := rel
    rw [p] at h
    have a := continuing w b i l h
    obtain ⟨_,_,j,m,_,e,_⟩ := move w b i (lives w b _ a)
    have q : physical w b i+stride w b*j=physical w b (i+1) := by
      rw [physical,physical,←Nat.mul_add,e]
    refine ⟨stride w b*j,Nat.mul_pos (positive w b) m,⟨w,b,i+1,a,genuine w b _ a,?_,?_⟩,?_⟩
    · rw [p,current,successor]
    · rw [f,←run_add,q]
    intro v u z
    rw [f,←run_add] at z
    cases r : bit w b
    · have t := within w b _ a r
      exact (rings w b r).2 _ (by omega) z
    exact quiet w b r _ z

theorem begins : simulation.Rel (first (input w b)) (encoding.row (b::w)) := by
  have h : physical w b 0=0 := by rw [physical,show time w b 0=0 from Nat.sub_self _,Nat.mul_zero]
  have l : Valid w b 0 := Or.inr (by omega)
  exact ⟨w,b,0,l,genuine w b 0 l,rfl,by rw [installed,h,run];rfl⟩

theorem correct : Halts CTS.next CTS.halted (first (input w b)) ↔
    Watched.alarm.eventually (encoding.row (b::w)) :=
  simulation.correct (begins w b)

theorem decision (u : Word) :
    let x := encoding.row u
    let s := first (input u.tail (u.headD false))
    (Halts CTS.next CTS.halted s ↔ Watched.alarm.eventually x) ∧
    (Failed (run x) 0 ↔ Watched.alarm.eventually x) ∧
    (Watched.alarm.eventually x ↔ total u%2=0) := by
  have h : bit u.tail (u.headD false)=odd (total u) := by
    cases u
    · rfl
    exact xor _ _
  have g := correct u.tail (u.headD false)
  rw [installed,List.tail_cons,List.headD_cons] at g
  dsimp only
  rw [installed]
  have s := (halting u.tail (u.headD false)).symm.trans g
  refine ⟨g,(heartbeat ..).trans s,s.symm.trans ?_⟩
  rw [h,odd,decide_eq_false_iff_not]
  omega

theorem summary :
    let n := w.length
    let k := cursor w
    let c := sender w b
    let x := start w b
    let a := activation w b
    let t := date w b
    a<t ∧ entry w b+t=reserve n ∧
    parse c 3 (c.row (time w b k)) k (rest w b)=true ∧
    run x a (port w b a)=odd (total (b::w)) ∧
    (∀ i≥(0:Int),run x t (atSite n+i)=run x a (port w b a+i)) ∧
    (Failed (run x) 0 ↔ Halts CTS.next CTS.halted (first (input w b))) ∧
    (bit w b=false → Watched.Control.First x (due w b)) ∧
    (bit w b=true → ∀ j, ¬Watched.alarm.fires (run x j)) :=
  ⟨activeEarly ..,appointment ..,(generatedRead ..).2.1,(spot ..).trans (xor ..),
    repeating w b,(heartbeat ..).trans (halting ..).symm,rings w b,quiet w b⟩

end Rule30.QueueVeto.Parity
