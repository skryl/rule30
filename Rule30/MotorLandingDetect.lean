import Rule30.QuickLibrarySteerHeard

/-!
A single moving bit enters the steering word at position six.
The remaining cells on its right can be the wake of a computation.
The detector checks one fixed physical site from time zero.
-/
namespace Rule30.Quick.Seven.Library.Steer.Motor.Landing
open Signal (heard matchAt delay plateQuiet arrives)

def mark (b : Bool) : Nat := if b then 0x316a9c7f2a else 0x216a9c7f2a

def Armed (x : Row) (j : Int) (b : Bool) := Front x j 38 (mark b)

variable {x : Row} {j : Int} {b : Bool} {t : Nat}

theorem layout (b : Bool) :
    mark b=cruise + 2^30 * (if b then 0xc5 else 0x85) ∧
    trigger (if b then 0xc5 else 0x85)=b := by cases b <;> decide

private theorem goesEast : test 38 (mark false) 32 [body true]=true := by decide +kernel

private theorem turns : test 38 (mark true) 30 [brake]=true := by decide +kernel

theorem east (h : Armed x j false) : Present (run x 11) (j+1) true := by
  obtain ⟨a,e,f⟩ := Front.goes h goesEast
  have eq : a=body true := List.mem_singleton.mp e
  subst a
  exact ⟨f.rail,f.word⟩

theorem turn (h : Armed x j true) : Front (run x 11) (j+1) 30 brake := by
  obtain ⟨a,e,f⟩ := Front.goes h turns
  rwa [List.mem_singleton.mp e] at f

theorem decision (h : Armed x j b) : run x 11 (j+27)=b := by
  rw [show j+27=j+1+↑(26:Nat) by omega]
  cases b
  · rw [←(east h).window 26 (by decide)]
    decide
  · rw [←(turn h).word 26 (by decide)]
    decide

theorem silence (h : Armed x j false) (far : 19≤j) (t : Nat) :
    run x t 0=run (wall j) t 0 := by
  by_cases lt : t<11
  · exact light_cone (fun i _ _ => h.rail i (by omega))
  let k := (t-11)/11
  let r := (t-11)%11
  have e : t=11+11*k+r := by unfold k r;omega
  have s : Present (run (run x 11) (11*k)) (j+1+↑k) true := by
    simpa only [dur,move,↓reduceIte,Int.one_mul] using (east h).repeat k
  rw [e,run_add,run_add,s.shield r 0 (by unfold r;omega),run_wall]
  unfold wall base
  congr 2
  omega

theorem exact (h : Armed x j b) (far : 19≤j) : heard x ↔ b=true := by
  cases b
  · constructor
    · rintro ⟨u,p,q,s⟩
      exact False.elim (plateQuiet j u ⟨(silence h far _).symm.trans p,
        (silence h far _).symm.trans q,(silence h far _).symm.trans s⟩)
    · intro e;contradiction
  · refine ⟨fun _ => rfl, fun _ => ?_⟩
    rcases reverse (turn h) with p|q
    · obtain ⟨u,_,signal⟩ := arrives p (by omega)
      exact ⟨11+(131+u),(delay _ _).mpr ((delay _ _).mpr signal)⟩
    obtain ⟨u,_,signal⟩ := arrives q (by omega)
    exact ⟨11+(142+u),(delay _ _).mpr ((delay _ _).mpr signal)⟩

end Rule30.Quick.Seven.Library.Steer.Motor.Landing
