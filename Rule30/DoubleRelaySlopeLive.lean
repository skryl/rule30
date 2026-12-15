import Rule30.DoubleRelaySlopeObserver

/-!
Short debit and credit groups skip the middle of the five body
slots. The observed number of reports determines the exact clock
boundaries. Both continuations of a last sign intervention are live.
-/
namespace Rule30.Two.Feedback.Five.Watch.Fold.Slope
open Wire (At Tape site flow)
open Window (alarm)

def slot (n i : Nat) := if i<2 then i else i+(5-n)
def atTick (n i : Nat) := if i=0 then 0 else 78+13*slot n i

theorem emitShort (u : Pair.Task) (q : Bool) : (taskReports u q).length≤5 := by
  cases u <;> cases q <;> decide +revert

theorem baseShort (u : Frame.Role) (q : Bool) : (group u q).length≤5 := by
  cases u with
  | debit b | credit b | bias b => cases b <;> cases q <;> decide
  | last | judge => cases q <;> decide

theorem short (x : Row) (s : Int) : (say x s).length≤5 := by
  rw [say]
  split
  · exact emitShort _ _
  exact baseShort _ _

theorem positive {n i : Nat} (l : n≤5) (h : i<n) :
    atTick n i<atTick n (i+1) ∧ atTick n (i+1)≤143 := by
  unfold atTick slot
  repeat' first | omega | split

def choice (a : Nat) (q : Bool) : Config := ⟨.base (if q then .add else .keep),a,0⟩

theorem select (a : Nat) (q : Bool) :
    advance (choice a q)=scan a 0 q ∧
    code (choice a q).pc=(if q then .incY (.base .scan) else .decY .scan .scan) := by
  cases q <;> exact ⟨rfl,rfl⟩

theorem single (s : Config) (i : Nat) :
    advance (iterateSource advance s i)=iterateSource advance s (i+1) := by
  induction i generalizing s with
  | zero => rfl
  | succ i ih => exact ih _

def payment (q : Bool) (a y : Nat) : Config := ⟨.pay q,a,y+q.toNat⟩

theorem paymentStep (q : Bool) (a y : Nat) :
    advance (payment q a y)=test (!q) a y := by cases q <;> rfl

set_option maxRecDepth 2500 in
inductive Live : Config → Row → Prop where
  | terminal {x r} (h : alarm.eventually x ↔ r=true) : Live (finish r) x
  | paying {m x ds q a y} (h : At m x ([2,0,0,0]++ds) q)
      (g : Live (test (!q) a y) (run x 52)) : Live (payment q a y) x
  | picked {m x ds q a} (h : At m x (0::ds) q)
      (g : Live (scan a 0 q) (run x 13)) : Live (choice a q) x
  | idle {m x ds q s} (h : At m x ds q) (l : 11≤ds.length)
      (p : say x (site m ds.length)=[]) (g : Live s (run x 143)) : Live s x
  | issuing {m x ds q s z i} (h : At m x ds q) (l : 11≤ds.length)
      (e : Run s (say x (site m ds.length)) z) (u : i<(say x (site m ds.length)).length)
      (g : Live z (run x 143)) :
      Live (iterateSource advance s i) (run x (atTick (say x (site m ds.length)).length i))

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
  | @paying m x ds q a y _ _ _ => cases q <;> contradiction
  | @picked m x ds q a _ _ _ => cases q <;> contradiction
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
  | @paying m x ds q a y d b _ =>
    rw [paymentStep]
    refine ⟨52,by decide,b,?_⟩
    intro j hj
    exact d.wait _ (by rw [List.length_append];simp;omega)
  | @picked m x ds q a d b _ =>
    rw [(select a q).1]
    refine ⟨13,by decide,b,?_⟩
    intro j hj
    exact d.wait _ (by rw [List.length_cons];omega)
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
    rw [single]
    by_cases endAt : i+1=(say x (site m ds.length)).length
    · refine ⟨143-atTick (say x (site m ds.length)).length i,by omega,?_,?_⟩
      · rw [←run_add,show atTick (say x (site m ds.length)).length i+(143-atTick (say x (site m ds.length)).length i)=143 by omega,endAt,←e.exact.1]
        exact g
      intro j hj
      rw [←run_add]
      exact h.wait _ (by omega)
    refine ⟨atTick (say x (site m ds.length)).length (i+1)-atTick (say x (site m ds.length)).length i,by omega,?_,?_⟩
    · rw [←run_add,show atTick (say x (site m ds.length)).length i+(atTick (say x (site m ds.length)).length (i+1)-atTick (say x (site m ds.length)).length i)=atTick (say x (site m ds.length)).length (i+1) by omega]
      exact .issuing h l e (by omega) g
    intro j hj
    rw [←run_add]
    exact h.wait _ (by omega)

def sim : Realizes code alarm where
  Rel := Live
  finish := Live.finish
  advance := Live.next

end Rule30.Two.Feedback.Five.Watch.Fold.Slope
