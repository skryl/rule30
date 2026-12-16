import Rule30.QueueVetoDualCode

/-! The simulation uses the new clock. Its first positive-duration
step also includes the initial delay to the first source slot. -/
namespace Rule30.QueueVeto.Frontier.Dual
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
open Uniform (epoch launch arrival instant slot)
open Uniform.Decoy (signalAt emptyAt)

variable (w : Word) (b : Bool)

def spent (i : Nat) := if i=0 then 0 else instant w b i
def Reads (i : Nat) :=
  let c := clock w b
  let t := instant w b i
  let s := current w b i
  State c s t ∧ parse c 3 (c.row t) i s.tape=true

theorem seen (i : Nat) (l : Valid w b i) : Reads w b i :=
  ⟨(commandAt w b i l).1,((commandAt w b i l).2 _ _).mpr ⟨rfl,rfl⟩⟩

theorem before (i : Nat) (l : Valid w b i) (h : bit w b=false) :
    spent w b i<report w.length := by
  have d := Frontier.within fixed w b i l h
  have p := (Uniform.schedule w b).2.2.1
  unfold Uniform.reportAt at p
  unfold spent instant report date
  split <;> omega

def Rel (s : CTS.Config program) (x : Row) := ∃ w b i,
  Valid w b i ∧ Reads w b i ∧ s=current w b i ∧ x=clean w b (spent w b i)

def simulation : Simulation (@CTS.next program) CTS.halted Watched.alarm where
  Rel := Rel
  finish := by
    intro s x r h
    obtain ⟨w,b,i,l,_,e,g⟩ := r
    rw [e] at h
    cases a : bit w b
    · have d := before w b i l a
      refine ⟨report w.length-spent w b i,?_⟩
      rw [g,clean,←run_add,Nat.add_sub_of_le (Nat.le_of_lt d)]
      exact (rings w b a).1
    exact False.elim (productive w b a i h)
  advance := by
    intro s x r h
    obtain ⟨w,b,i,l,_,e,g⟩ := r
    rw [e] at h
    have m := continuing w b i l h
    obtain ⟨j,a,_,z,_⟩ := uniqueMove w b i m
    have d : spent w b i<spent w b (i+1) := by
      rw [spent,spent,if_neg (show i+1≠0 by omega)]
      split <;> omega
    refine ⟨spent w b (i+1)-spent w b i,by omega,
      ⟨w,b,i+1,m,seen w b _ m,?_,?_⟩,?_⟩
    · rw [e,current,successor]
    · rw [g,clean,←run_add,Nat.add_sub_of_le (Nat.le_of_lt d)]
    intro t f p
    rw [g,clean,←run_add] at p
    cases u : bit w b
    · have v := before w b _ m u
      exact (rings w b u).2 _ (by omega) p
    exact quiet w b u _ p

theorem begins : simulation.Rel (first (data w b)) (boot w b) :=
  ⟨w,b,0,Or.inr (by omega),seen w b _ (Or.inr (by omega)),rfl,rfl⟩

theorem decision (u : Word) :
    let x := encode.row u
    let s := first (data u.tail (u.headD false))
    (Halts CTS.next CTS.halted s ↔ Watched.alarm.eventually x) ∧
    (Failed (run x) 0 ↔ Watched.alarm.eventually x) ∧
    (Watched.alarm.eventually x ↔ total u%2=0) := by
  have h : bit u.tail (u.headD false)=odd (total u) := by
    cases u
    · rfl
    exact Parity.xor _ _
  have g := simulation.correct (begins u.tail (u.headD false))
  dsimp only
  rw [installed]
  have s := (halting u.tail (u.headD false)).symm.trans g
  refine ⟨g,(heartbeat ..).trans s,s.symm.trans ?_⟩
  rw [h,odd,decide_eq_false_iff_not]
  omega

end Rule30.QueueVeto.Frontier.Dual
