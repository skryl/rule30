import Rule30.BobbinRelayRailTwinStageRaceGuardPort

/-!
A high gate starts a fresh count at zero. A low gate on a positive
input passes the old count. Normal execution generates a high
exactly on zero. The explicit trials isolate this control dependence.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Race.Guard
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxHeartbeats 7000000
set_option maxRecDepth 8000


variable {x y s : Tape} {n i : Nat} {a b : Bool}

theorem agree (hn : 2≤n) {u : Trace} (h : Future x n u)
    (e : ∀j<n,x j=y j) : Future y n u := by
  induction u generalizing x y with
  | nil => rfl
  | cons p u ih =>
    rw [future_cons] at h ⊢
    refine ⟨?_,ih h.2 (Rec.pushSame e)⟩
    have t := h.1
    rw [show n=n-2+2 by omega,Growth.decode] at t ⊢
    rw [←e _ (by omega),←e _ (by omega)]
    exact t

def choice (i : Nat) (v : Bool) := if v then 0 else i

theorem route (hn : 2≤n) (p : 0<i) (h : Primed x n pulse (15*i) (Turn.lead a))
    (d : drop x n=load b s)
    (e : ∀j<n,push x j=y j) (f : drop y (n+1)=suffix b s) :
    Primed (steps y 134) (n+195) pulse (15*choice i (y n)) (Turn.lead b) ∧
    drop (steps y 134) (n+195)=s := by
  cases c : y n with
  | false =>
    obtain ⟨l,r⟩ := contact h d
    have eq : push x=y := by
      funext j
      by_cases a : j<n
      · exact e _ a
      by_cases b : j=n
      · subst j
        rw [c]
        exact l.trans (by simp [show i≠0 by omega])
      obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show n+1≤j by omega)
      exact congrFun (r.trans f.symm) k
    rw [←eq]
    exact execute hn h d
  | true =>
    have z := source h
    rw [front,if_neg (by simp [show i≠0 by omega])] at z
    have y0 : Future (push x) n (pulse.reverse.drop 1) := (future_cons.mp z).2
    exact openGate hn (agree hn y0 e) c f

theorem edits (d : drop x n=load b s) (h : Primed x n pulse (15*i) (Turn.lead a))
    (v : Bool) : drop (replace (push x) n v) (n+1)=suffix b s := by
  funext j
  rw [drop,replace,if_neg (by omega)]
  exact congrFun (contact h d).2 j

theorem diagnostic (hn : 2≤n) (p : 0<i) (h : Primed x n pulse (15*i) (Turn.lead a))
    (d : drop x n=load b s) (v : Bool) :
    let y := replace (push x) n v
    Primed (steps y 134) (n+195) pulse (15*choice i v) (Turn.lead b) ∧
    drop (steps y 134) (n+195)=s := by
  have t := route (y:=replace (push x) n v) hn p h d (fun j l => (if_neg (show j≠n by omega)).symm) (edits d h v)
  rw [show replace (push x) n v n=v from if_pos rfl] at t
  exact t

theorem xorTrial (hn : 2≤n) (h : Primed x n pulse (15*i) (Turn.lead a))
    (d : drop x n=load b s) (v : Bool) :
    steps (replace (push x) n v) 2 (n+3)=result v b := by
  have q : state (push (replace (push x) n v)) n=warm := by
    rw [←(pair h).2]
    rw [show n=n-2+2 by omega,Growth.decode,Growth.decode,
      replace,if_neg (by omega),replace,if_neg (by omega)]
  have e := (copies hn q (edits d h v)).2.2.2
  rw [show replace (push x) n v n=v from if_pos rfl] at e
  exact e

theorem readTrial (hn : 2≤n) (p : 0<i) (h : Primed x n pulse (15*i) (Turn.lead a))
    (d : drop x n=load b s) (v : Bool) {j : Nat} (l : j≤choice i v) :
    Rule30.run (Rec.trial (row x) 1 (1-↑n) v) (134+15*j)
      (↑(135+15*j)-↑(n+194))=(j != choice i v) := by
  have f := AndWave.exactFront (diagnostic hn p h d v).1
  rw [show n+195=n+194+1 by omega] at f
  have z := forward_sample f l
  rw [run_eq,←steps_add] at z
  have e := Rec.placed x n 1 v (135+15*j) (n+194) (by omega)
  rw [show 135+15*j-1=134+15*j by omega,Rec.edited,run_eq _ 1,run_eq] at e
  exact e.symm.trans z

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Race.Guard
