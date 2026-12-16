import Rule30.CompassQueueFlareReelFullRead

/-! A positive-duration Simulation and a CTS.Certificate for the specific two-appendant program (00,01), on every finite binary word. The independent vertical detector and the spatial certificate concern the same autonomous orbit. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Reel.Full

open Rule30.Quick.Stop.Free.Port.Cadence
open Mill (trace First double splice slide slideRun slideWord)
open Mill.Socket (bare clock Quiet Hit)
open Drift.Scan (yes date)
open Spool (first_step first_zero second_step second_zero)
open Center (word_bit)
open Center.Reverse (word short)
set_option Elab.async false

def represents (c : Cfg) (x : Row) :=
  ∃ v j, liveAt v j ∧ c=reader (run (layout v)) v.length j ∧
    x=run (layout v) (tick v.length j)

variable {v : Word} {n i j t : Nat} {x : Row} {c : Cfg}

theorem elapsed (a : liveAt v j) (g : ¬running v) :
    tick v.length j<report v.length := by
  have l := bound_time a g
  have b := safe_bound v
  have k : j≤4*v.length := by omega
  rw [tick,if_pos k]
  exact Nat.lt_of_le_of_lt (fast_bound k) (before v.length).1

theorem initial (v : Word) : represents (origin v) (code.row v) := by
  have h : liveAt v 0 := fun _ l => by omega
  refine ⟨v,0,h,?_,?_⟩
  · rw [observed h];rfl
  rw [encoded,tick,if_pos (by omega)]
  rfl

theorem finish (s : represents c x) (h : CTS.halted c) : detector.eventually x := by
  obtain ⟨v,j,a,rfl,rfl⟩ := s
  rw [observed a] at h
  have g := (halts v).mp ⟨j,h⟩
  have u := elapsed a g
  refine ⟨report v.length-tick v.length j,?_⟩
  rw [←run_add,Nat.add_sub_of_le (Nat.le_of_lt u)]
  exact received g

theorem advance_state (s : represents c x) (h : ¬CTS.halted c) :
    ∃k : Nat,0<k ∧ represents (CTS.next c) (run x k) ∧
      ∀i<k,¬detector.fires (run x i) := by
  obtain ⟨v,j,a,rfl,rfl⟩ := s
  rw [observed a] at h ⊢
  have b : liveAt v (j+1) := by
    intro l d
    by_cases e : l=j
    · rw [e];exact h
    exact a _ (by omega)
  have g := ordered v.length j
  refine ⟨tick v.length (j+1)-tick v.length j,by omega,⟨v,j+1,b,?_,?_⟩,?_⟩
  · rw [observed b,atStep,atStep,next]
  · rw [←run_add,Nat.add_sub_of_le (Nat.le_of_lt g)]
  intro l u y
  rw [←run_add] at y
  have z := answers (v:=v) y
  have := elapsed b z.1
  omega

def sim : Simulation (@CTS.next program) (@CTS.halted program) detector :=
  ⟨represents,finish,advance_state⟩

def certificate : CTS.Certificate program := ⟨code,detector,sim,initial⟩

theorem result (v : Word) :
    let f := run (code.row v)
    (∀j,liveAt v j → reader f v.length j=atStep v j) ∧
    (Halts CTS.next CTS.halted (origin v) ↔ detector.eventually (code.row v)) ∧
    ((∃t,double (fun t => f t 2) t) ↔ Halts CTS.next CTS.halted (origin v)) ∧
    (Halts CTS.next CTS.halted (origin v) →
      First (fun t => detector.fires (f t)) (report v.length) ∧
      First (double (fun t => f t 2)) (due v.length)) ∧
    (¬Halts CTS.next CTS.halted (origin v) → Quiet (fun t => f t 2)) := by
  dsimp only
  refine ⟨?_,certificate.correct v,intrinsic v,?_,?_⟩
  · rw [encoded]
    exact fun _ h => observed h
  · rw [encoded,halts]
    intro e
    refine ⟨⟨received e,?_⟩,(sounded e).first⟩
    intro t l g
    exact Nat.not_le_of_lt l (answers g).2
  rw [encoded,halts]
  intro h
  by_cases e : running v
  · exact quiet e
  exact False.elim (h e)

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Reel.Full
