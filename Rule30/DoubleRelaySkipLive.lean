import Rule30.DoubleRelaySkipObserver

/-!
An empty frame consumes 143 ticks without advancing the
source. Active frames report one to four instructions. The
raw six bits determine their PC, zero branch and timetable.
-/
namespace Rule30.Two.Feedback.Five.Watch.Fold.Skip
open Wire (At Tape site flow)
open Window (alarm)

def atTick (i : Nat) := if i=0 then 0 else 78+13*i

theorem short (x : Row) (s : Int) : (say x s).length≤4 := by
  rw [say]
  cases op x s <;> cases x s <;> decide +revert

theorem positive {n i : Nat} (l : n≤4) (h : i<n) :
    atTick i<atTick (i+1) ∧ atTick (i+1)≤143 := by
  unfold atTick
  repeat' first | omega | split

theorem succStep (s : Config) (i : Nat) :
    advance (iterateSource advance s i)=iterateSource advance s (i+1) := by
  induction i generalizing s with
  | zero => rfl
  | succ i ih => exact ih _

set_option maxRecDepth 2500 in
inductive Live : Config → Row → Prop where
  | terminal {x r} (h : alarm.eventually x ↔ r=true) : Live (finish r) x
  | idle {m x ds q s} (h : At m x ds q) (l : 11≤ds.length)
      (p : say x (site m ds.length)=[]) (g : Live s (run x 143)) : Live s x
  | issuing {m x ds q s z i} (h : At m x ds q) (l : 11≤ds.length)
      (e : Run s (say x (site m ds.length)) z) (u : i<(say x (site m ds.length)).length)
      (g : Live z (run x 143)) :
      Live (iterateSource advance s i) (run x (atTick i))

variable {m : Nat} {s z : Config} {x : Row} {q : Bool} {ds : Tape}

theorem Live.start (h : At m x ds q) (l : 11≤ds.length)
    (e : Run s (say x (site m ds.length)) z) (g : Live z (run x 143)) : Live s x := by
  by_cases d : say x (site m ds.length)=[]
  · rw [d] at e
    cases e
    exact .idle h l d g
  exact Live.issuing (i:=0) h l e (List.length_pos_iff.mpr d) g

theorem Live.finish (h : Live s x) (v : done s) : alarm.eventually x := by
  induction h with
  | @terminal x r g => cases r with
    | true => exact g.mpr rfl
    | false => contradiction
  | idle _ _ _ _ ih =>
    obtain ⟨t,b⟩ := ih v
    exact ⟨143+t,by rw [run_add];exact b⟩
  | issuing _ _ e u _ _ => exact False.elim ((e.exact.2 _ u).1 v)

theorem Live.next (h : Live s x) (v : ¬done s) :
    ∃ t : Nat, 0<t ∧ Live (advance s) (run x t) ∧
      ∀ j<t, ¬alarm.fires (run x j) := by
  induction h with
  | @terminal x r g => cases r with
    | true => exact False.elim (v rfl)
    | false =>
      have off : ¬alarm.eventually x := by rw [g];decide
      refine ⟨1,by decide,Live.terminal (r:=false) ?_,fun j _ b => off ⟨j,b⟩⟩
      apply iff_of_false _ (by decide)
      rintro ⟨t,a⟩
      exact off ⟨1+t,by rw [run_add];exact a⟩
  | @idle m x ds q s a l _ _ ih =>
    obtain ⟨t,_,b,e⟩ := ih v
    refine ⟨143+t,by omega,by rw [run_add];exact b,?_⟩
    intro j hj
    by_cases p : j<143
    · exact a.wait _ (by omega)
    rw [show j=143+(j-143) by omega,run_add]
    exact e _ (by omega)
  | @issuing m x ds q s z i h l e u g _ =>
    have f := short x (site m ds.length)
    obtain ⟨a,b⟩ := positive f u
    rw [succStep]
    by_cases endAt : i+1=(say x (site m ds.length)).length
    · refine ⟨143-atTick i,by omega,?_,?_⟩
      · rw [←run_add,show atTick i+(143-atTick i)=143 by omega,endAt,←e.exact.1]
        exact g
      intro j hj
      rw [←run_add]
      exact h.wait _ (by omega)
    refine ⟨atTick (i+1)-atTick i,by omega,?_,?_⟩
    · rw [←run_add,show atTick i+(atTick (i+1)-atTick i)=atTick (i+1) by omega]
      exact .issuing h l e (by omega) g
    intro j hj
    rw [←run_add]
    exact h.wait _ (by omega)

def sim : Realizes code alarm where
  Rel := Live
  finish := Live.finish
  advance := Live.next

end Rule30.Two.Feedback.Five.Watch.Fold.Skip
