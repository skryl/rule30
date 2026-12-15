import Rule30.TwoReachDwellScript

/-!
The stage clock, packet sampling positions and gate order are independent
of both program and input. Window membership is only a pair of interval
tests. On an enabled slot the physical machine checks the actual program.
-/
namespace Rule30.Two.Reach.First.Resident
open Ray (Label State Table)
open Barrington (Cycle)
open Barrington.Uniform (values)
open Feedback.Five (eval packet detector)
open Feedback.Five.Serial (Input words)
variable {m : Nat} (p : Table m) (s : State m)

def feed : Input := fun k => read p s (Flow.pin stages k)
def row := Dense.row (feed p s) 4
def tick := Flow.tick stages
def site := Flow.site stages
def finite (t : Nat) := Feedback.Five.board (words (feed p s) (Flow.count stages t)) 4

theorem aligned (t : Nat) : words (feed p s) (Flow.count stages t)=
    (Flow.series stages t).map (read p s) := by
  unfold words
  apply List.ext_getElem (by rw [List.length_map,List.length_range,List.length_map];rfl)
  intro i h g
  rw [List.length_map,List.length_range] at h
  rw [List.getElem_map,List.getElem_range,feed,Flow.stable stages h,
    List.getElem?_eq_getElem h,List.getElem_map]
  rfl

theorem answer (t : Nat) (z : Feedback.Five.State) :
    eval (words (feed p s) (Flow.count stages t)) z=
      Cycle.a.effect (Global.accepted (values p s) t) z := by
  rw [aligned,(simulation p s t).same,Global.answers p s t]

theorem raw (k : Nat) :
    run (row p s) (39*k) (Dense.wire k)=read p s (Flow.pin stages k) :=
  Dense.launch _ _ _

theorem observed (t : Nat) :
    run (row p s) (tick t) (site t)=(!Global.accepted (values p s) t) := by
  have g := Dense.bit (feed p s) 4 (Flow.count stages t) 5 (by decide)
  have e (b : Bool) : (packet (Cycle.a.effect b 4)).testBit 5=(!b) := by cases b <;> rfl
  rw [answer,e] at g
  exact g

theorem sample (t : Nat) :
    run (row p s) (tick t) (site t)=false ↔
      ∃ i, Global.release m i≤t+1 ∧ stopped p (iterateSource (step p) s i) := by
  rw [observed,Bool.not_eq_false',Global.accepted_iff]

theorem bounded (h : Nat) :
    run (row p s) (tick (Global.epoch m h)) (site (Global.epoch m h))=false ↔
      ∃ i, i≤h ∧ stopped p (iterateSource (step p) s i) := by
  rw [sample,← Global.sample]
  exact Global.bounded p s h

theorem halts :
    Halts (step p) (stopped p) s ↔ ∃ t, run (row p s) (tick t) (site t)=false := by
  simp only [sample,← Global.sample]
  exact Global.halts p s

theorem resources (m h : Nat) :
    tick (Global.epoch m h)≤195*(Global.release m h*Global.release m h+2*Global.release m h) := by
  have v := size (Global.epoch m h)
  rw [Global.epoch_succ] at v
  unfold tick Flow.tick
  omega

theorem pulse (t j : Nat) :
    detector.fires (run (finite p s t) j) ↔
      j=Feedback.Five.date (Flow.count stages t) ∧
        ∃ i, Global.release m i≤t+1 ∧ stopped p (iterateSource (step p) s i) := by
  rw [finite,Feedback.Five.pulse,Dense.words_length,answer,← Global.accepted_iff]
  apply and_congr Iff.rfl
  cases Global.accepted (values p s) t <;> decide

/-- A stage with no possible accepting table carries only rotations. -/
theorem quiet {t : Nat} (e : ¬possible s t) :
    ((stages t++Flow.mark).map (read p s))=
      List.replicate (stages t++Flow.mark).length false := by
  apply List.map_eq_replicate_iff.mpr
  intro pin f
  simp only [stages,Flow.mark,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at f
  rcases f with (f|rfl|rfl|rfl)|rfl|rfl
  · simp only [body,List.mem_flatMap] at f
    obtain ⟨n,_,q,_,w,h,g⟩ := f
    have off := Bool.eq_false_iff.mpr (fun a => e (realized s h a))
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp g
    simp [read,off]
  all_goals rfl

theorem quiet_interval {a b : Nat}
    (e : ∀ t, a<t → t≤b → ¬possible s t) (k : Nat)
    (l : Flow.count stages a≤k) (h : k<Flow.count stages b) :
    feed p s k=false := by
  induction b with
  | zero =>
    obtain ⟨u,r⟩ := Flow.later stages (Nat.zero_le a)
    unfold Flow.count at l h
    rw [r,List.length_append] at l
    omega
  | succ b ih =>
    by_cases g : k<Flow.count stages b
    · exact ih (fun t v j => e t v (by omega)) g
    have ab : a<b+1 := by
      apply Nat.lt_of_not_ge
      intro v
      obtain ⟨u,r⟩ := Flow.later stages (show b+1≤a by omega)
      unfold Flow.count at l h
      rw [r,List.length_append] at l
      omega
    have w := quiet p s (e (b+1) ab (by omega))
    have z : ((Flow.series stages (b+1)).map (read p s))[k]?=some false := by
      rw [Flow.series,List.append_assoc,List.map_append,w,
        List.getElem?_append_right (by rw [List.length_map];exact Nat.le_of_not_gt g)]
      apply List.getElem?_eq_some_iff.mpr
      refine ⟨?_,List.getElem_replicate _⟩
      rw [List.length_replicate,List.length_map]
      unfold Flow.count at g h
      rw [Flow.series,List.append_assoc,List.length_append] at h
      omega
    rw [List.getElem?_map,List.getElem?_eq_getElem h] at z
    rw [feed,Flow.stable stages h,List.getElem?_eq_getElem h]
    exact Option.some.inj z

theorem eventual (s : State m) :
    ∃ a, ∀ p : Table m, ∀ k, Flow.count stages a≤k → feed p s k=false := by
  obtain ⟨a,h⟩ := exhausted s
  exact ⟨a, fun u k l => quiet_interval u s (fun t g _ => h t (by omega)) k l (Flow.bound _ _)⟩

end Rule30.Two.Reach.First.Resident
