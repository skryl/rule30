import Rule30.WatchHeadCanalHarvestSource

/-! The three independent Wire switches and period-eight clock
are unchanged. Their raw field is p001 followed by blank cells. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Harvest
open Watched.Control.Motion.Vault (Ray.walk)
open Ruler (frame)
open Fast (Clock)

variable (n m : Nat) (p a b : Bool)

theorem shape : Fast.shape (prog m p)=[1,0,5*m+5,0,0] := by
  change [1,0,(cargo m).length,0,0]=_
  simp [cargo,zeros]

theorem raw : Fast.raw (prog m p)=p::false::false::true::zeros m := by
  change ([[p],[],cargo m,[],[]] : List (List Bool)).flatten=_
  simp [cargo]

theorem loaded : (Wire.sender n p a b).Loaded (prog m p) := by
  unfold Clock.Loaded
  rw [raw,Clock.table]
  apply List.ext_getElem
  · rw [List.length_ofFn]
  intro i l h
  rw [List.getElem_ofFn]
  change frame (Wire.place n p a b) 7 (Wire.root n+36+1+↑i)=_
  rw [show Wire.root n+36+1+↑i=Wire.root n+↑(37+i:Nat) by omega,(Wire.upper n p a b).run]
  by_cases t : i<4
  · rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 by omega) with k|k|k|k <;> subst i <;>
      simp only [List.getElem_cons_succ,List.getElem_cons_zero] <;>
      cases p <;> cases a <;> cases b <;> decide +kernel
  obtain ⟨k,rfl⟩ : ∃ k : Nat,i=k+4 := ⟨i-4,by omega⟩
  have z : Ray.walk (Wire.bits p a b) 7<2^41 := by
    cases p <;> cases a <;> cases b <;> decide +kernel
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le z (Nat.pow_le_pow_right (by decide) (by omega)))]
  simp only [List.getElem_cons_succ,zeros,List.getElem_replicate]

theorem seen (i : Nat) :
    (Wire.sender n p a b).RawReport [1,0,5*m+5,0,0] 3 i 0 ↔
    (goal m p).marked (current m p a b i) := by
  let q := Wire.sender n p a b
  have h := q.rawMarkedStep (p:=goal m p) (loaded n m p a b)
    (q.start (p:=prog m p) (w:=[a,b]) rfl) i
  change _ ↔ q.RawReport (Fast.shape (prog m p)) 3 i 0 at h
  rw [shape] at h
  exact h.symm

theorem launch (i : Nat) (h : i≤count m) :
    let q := Wire.sender n true true b
    ∃ j, Age.Run (prog m true) q 0 i j ∧ q.State (current m true true b i) j := by
  intro q
  have add {r j d k : Nat} (v : Age.Run (prog m true) q r k j)
      (u : Age.valid (prog m true) q j d) :
      Age.Run (prog m true) q r (k+1) (j+d) := by
    induction v with
    | ready => exact .step u (.ready _)
    | step g _ ih => exact .step g (ih u)
  induction i with
  | zero => exact ⟨0,.ready _,q.start (p:=prog m true) (w:=[true,b]) rfl⟩
  | succ i ih =>
    obtain ⟨j,v,s⟩ := ih (by omega)
    obtain ⟨u,t⟩ := (q.rawTransition (loaded n m true true b) s).1.mpr (prior m b i h).1
    have r := add v (.inr ⟨loaded n m true true b,t⟩)
    exact ⟨_,r,r.endState (q.start (p:=prog m true) (w:=[true,b]) rfl)⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Harvest
