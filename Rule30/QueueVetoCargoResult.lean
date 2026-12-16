import Rule30.QueueVetoCargoControl

/-! One marker, checked without interruption. Simulation
uses ordinary queue exhaustion. The source family has
unbounded data and write count but decidable behavior. -/
namespace Rule30.QueueVeto.Cargo
open Rotor.Front.Pair.Compass
open Queue.Tower.Sentry.Canal
open Queue.Fast (Clock Top)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age elapsed body parse State Move)
open Ruler (frame)
open Pulse (Word)
open Repetition

variable (w : Word) (b : Bool)

theorem within (i : Nat) (h : i≤rank w.length) :
    physical w false i<due w.length := by
  have a : physical w false i≤physical w false (rank w.length) := by
    rcases Nat.eq_or_lt_of_le h with rfl|r
    · exact Nat.le_refl _
    exact Nat.mul_le_mul_left _ (Nat.le_of_lt (Queue.Binary.earlier
      (loaded w false) rfl (alive w false) r))
  have g := early w
  unfold due
  omega

def Rel (s : CTS.Config program) (x : Row) :=
  ∃ w b i,(b=true ∨ i≤rank w.length) ∧ s=current w b i ∧ x=run (start w b) (physical w b i)

def simulation : Simulation (C:=CTS.Config program) CTS.next CTS.halted Watched.alarm where
  Rel := Rel
  finish := by
    intro s x rel h
    obtain ⟨w,b,i,l,p,f⟩ := rel
    rw [p] at h
    cases b
    · have r := within w i (by simp at l;exact l)
      refine ⟨due w.length-physical w false i,?_⟩
      rw [f,←run_add,Nat.add_sub_of_le (Nat.le_of_lt r)]
      exact (rings w).1
    exact False.elim (productive w i h)
  advance := by
    intro s x rel h
    obtain ⟨w,b,i,l,p,f⟩ := rel
    rw [p] at h
    have a : b=true ∨ i+1≤rank w.length := by
      cases b with
      | true => exact Or.inl rfl
      | false =>
        have r : i≠rank w.length := by
          intro e
          rw [e,drain] at h
          exact h rfl
        simp at l
        exact Or.inr (by omega)
    have g : live program (input w b) (i+1) := by
      intro j u
      rcases a with rfl|z
      · exact productive w j
      exact alive w b j (by omega)
    obtain ⟨_,_,j,m,_,e,_⟩ := move w b i g
    have q : physical w b i+stride w b*j=physical w b (i+1) := by
      rw [physical,physical,←Nat.mul_add,e]
    refine ⟨stride w b*j,Nat.mul_pos (positive w b) m,⟨w,b,i+1,a,?_,?_⟩,?_⟩
    · rw [p,current,successor]
    · rw [f,←run_add,q]
    intro v u z
    rw [f,←run_add] at z
    cases b
    · have r := within w (i+1) (by simp at a;exact a)
      exact (rings w).2 _ (by omega) z
    exact quiet w _ z

theorem begins : simulation.Rel (first (input w b)) (encoding.row (b::w)) := by
  have h : physical w b 0=0 := by rw [physical,show time w b 0=0 from Nat.sub_self _,Nat.mul_zero]
  exact ⟨w,b,0,Or.inr (by omega),rfl,by rw [installed,h,run]⟩

theorem correct : Halts CTS.next CTS.halted (first (input w b)) ↔
    Watched.alarm.eventually (encoding.row (b::w)) :=
  simulation.correct (begins w b)

theorem commonRead (v : Word) (b : Bool) :
    let n := v.length
    let w := write v
    let x := encoding.row (b::w)
    let y := run x (date n)
    let c := sender w b
    physical w b (count n)=date n ∧
    parse c 6 (tile w b) (count n) (payload w b)=true ∧
    (∀ i, i<n → c.tap (dataRank n i)=ref.tap (dataRank n i)) ∧
    (∀ i,(h : i<v.length) → y (coord n i)=v[i]) ∧
    y (terminalSite n)=b ∧
    (Halts CTS.next CTS.halted (first (input w b)) ↔ Watched.alarm.eventually x) ∧
    (Failed (run x) 0 ↔ Watched.alarm.eventually x) ∧
    (b=false → Watched.Control.First x (due n)) ∧
    (b=true → ∀ t, ¬Watched.alarm.fires (run x t)) := by
  let w := write v
  have l : w.length=v.length := written v
  have a := synchronized w b
  have u := value w b
  have f := rings w
  have g := correct w b
  rw [installed] at g
  rw [l] at a f
  rw [contact,l] at u
  dsimp only
  rw [installed]
  refine ⟨a,?_,fun i h => tap _ _ _ (Nat.le_of_lt (by rw [l];exact before h)),
    ?_,u,g,(heartbeat w b).trans ((halting w b).symm.trans g),?_,?_⟩
  · rw [←l]
    exact (generatedRead w b).2.1
  · intro i h
    have d := programmed v b i h
    rw [contact,written] at d
    exact d
  · rintro rfl
    exact f
  rintro rfl
  exact quiet w

end Rule30.QueueVeto.Cargo
