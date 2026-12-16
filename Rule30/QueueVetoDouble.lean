import Rule30.QueueVetoPhase

/-! Two consecutive zeros at a single fixed site are enough for
every initial phase, even on the very first row. -/
namespace Rule30.QueueVeto.Contact
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Packet

variable {x : Row} {b : Int} {a t : Nat}

theorem exactPair {p : Bool} (h : record x b p t) (i : Nat) (l : i+1≤t) :
    (run x i b=false ∧ run x (i+1) b=false) ↔ i+1=t := by
  induction i generalizing x t p with
  | zero =>
    cases t with
    | zero => omega
    | succ k =>
      rw [record] at h
      have e := h.2
      cases k with
      | zero =>
        rw [record] at e
        simpa [run] using e.1
      | succ k =>
        rw [record] at e
        have f : ¬(x b=false ∧ step x b=false) := by
          rintro ⟨r,s⟩
          have u := e.1
          rw [r,s] at u
          contradiction
        simpa [run] using f
  | succ i ih =>
    cases t with
    | zero => omega
    | succ k =>
      rw [record] at h
      have v := ih h.2 (by omega)
      rw [show i+1+1=1+(i+1) by omega,run_add x 1,show i+1=1+i by omega,run_add x 1]
      rw [show 1+(1+i)=i+1+1 by omega,show 1+i=i+1 by omega,Nat.succ.injEq]
      exact v

def lagAt (x : Row) (b : Int) (a t : Nat) := delay ((a+t)%13) (east (run x t) b)

theorem timing (h : Lower x b a) (f : First x b t) :
    Onset (two x b) (t+lagAt x b a t) := by
  have m := intact h f.2
  have r := forced (m t (by omega)) f.1
  let k := lagAt x b a t
  have p : 12≤k := (lag ..).1
  have q (v : Nat) (s : 0<v) (l : v≤k) : two x b (t+v) ↔ v=k := by
    obtain ⟨i,rfl⟩ : ∃ i, v=i+1 := ⟨v-1,by omega⟩
    rw [two,show t+(i+1)-1=t+i by omega,run_add x t,run_add x t,
      and_iff_right (show 1≤t+(i+1) by omega)]
    exact exactPair r i l
  refine ⟨(q k (by omega) (Nat.le_refl k)).mpr rfl,?_⟩
  intro i l
  change i<t+k at l
  by_cases u : i≤t
  · exact (silent (a:=a) (fun j d => m j (by omega))).1
  have a : (t+(i-t))=i := by omega
  have e := q (i-t) (by omega) (by omega)
  rw [a] at e
  exact fun v => (show i-t≠k by omega) (e.mp v)

theorem pairCriterion (h : Lower x b a) :
    (∃ t, hit (run x t) b) ↔ ∃ u, two x b u := by
  constructor
  · rintro ⟨u,r⟩
    induction u using Nat.strongRecOn with
    | ind u ih =>
      by_cases l : ∃ i<u, hit (run x i) b
      · obtain ⟨i,j,g⟩ := l
        exact ih i j g
      exact ⟨_,(timing h ⟨r,fun i j g => l ⟨i,j,g⟩⟩).1⟩
  rintro ⟨u,r⟩
  apply Classical.byContradiction
  intro g
  exact (quiet h (fun t f => g ⟨t,f⟩) u).1 r

end Rule30.QueueVeto.Contact
