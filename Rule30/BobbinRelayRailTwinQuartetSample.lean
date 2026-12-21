import Rule30.BobbinRelayRailTwinQuartetPinWeight
import Rule30.BobbinRelayRailTwinSample

/-!
External samples for a four-label cut. A first low identifies the
whole-pulse count. Three later raw cells identify the label. When
the label is restricted to A and B, one cell suffices. All sample
times are ordinary forward ticks.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Quartet.Sample
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxHeartbeats 260000
set_option maxRecDepth 4800

variable {x : Tape} {n i r k : Nat} {j : Label} {m : Trace} {q : Carry}

theorem stateAt (h : Future x n m) (e : m[k]?=some q) :
    state (push (steps x k)) n=q := by
  induction m generalizing x k with
  | nil => simp at e
  | cons v m ih =>
    obtain ⟨a,b⟩ := future_cons.mp h
    cases k with
    | zero =>
      simp at e
      exact a.trans e
    | succ k =>
      rw [show k+1=1+k by omega,steps_add]
      exact ih b (by simpa using e)

theorem pastAt (h : Primed x n pulse (15*i+10) m) :
    trace (steps x (15*i)) n (15*i)=train pulse [] i := by
  have e := h.train
  have d : past pulse (15*i+10)=pulse.drop 5 ++ train pulse [] i := by
    unfold past part
    rw [show (15*i+10)%15=10 by omega,show (15*i+10)/15=i by omega]
  rw [d,steps_add,Nat.add_comm (15*i) 10,Profile.join,reverse_cancel] at e
  exact (List.append_inj e (size _ _ 10)).2

theorem before (h : trace (steps x (15*i)) n (15*i)=train pulse [] i) (l : r<i) :
    state (push (steps x (15*r+10))) n=warm := by
  induction i with
  | zero => omega
  | succ i ih =>
    have p : trace (steps x (15*i+15)) n (15+15*i)=pulse ++ train pulse [] i := by
      rw [Nat.add_comm 15 (15*i),←Nat.mul_succ]
      exact h
    rw [Profile.join,steps_add,reverse_cancel] at p
    obtain ⟨e,f⟩ := List.append_inj p (size _ _ 15)
    by_cases d : r=i
    · subst r
      have u := Profile.join (steps (steps x (15*i)) 15) n 4 11
      rw [show 4+11=15 from rfl,e,show steps (steps x (15*i)) 15=
          steps (steps x (15*i+11)) 4 by rw [←steps_add,←steps_add],
          reverse_cancel] at u
      change pulse.take 4 ++ pulse.drop 4=_ at u
      have a := (List.append_inj u.symm (size _ _ 4)).2
      exact (List.cons.inj a).1
    exact ih f (by omega)

def even : Label → Bool
  | .a | .c => true
  | _ => false

theorem measurements (j : Label) :
    ∀w ∈ marks j,w[0]?=some cold ∧
      (w[3]?.getD cold).bit=even j ∧
      (w[6]?.getD cold).bit=(j==.d) ∧
      (w[8]?.getD cold).bit=(j != .a) ∧ 8<w.length := by
  intro w h
  cases j with
  | a | b | d =>
    rw [List.mem_singleton.mp h]
    exact ⟨rfl,rfl,rfl,rfl,by decide⟩
  | c =>
    rcases List.mem_cons.mp h with e|e
    · rw [e];exact ⟨rfl,rfl,rfl,rfl,by decide⟩
    rw [List.mem_singleton.mp e]
    exact ⟨rfl,rfl,rfl,rfl,by decide⟩

theorem unwrap {u v b : Bool} (h : Growth.triple u v=if b then warm else cold) : u=b := by
  cases u <;> cases v <;> cases b <;> first | rfl | contradiction

theorem count (h : AtLabel x (n+2) i j) (l : r≤i) :
    steps x (15*r+10) n=(r != i) := by
  obtain ⟨w,u,d⟩ := h
  apply unwrap (v:=steps x (15*r+10) (n+1))
  rw [←Growth.decode]
  by_cases a : r=i
  · subst r
    rw [if_neg (by simp)]
    exact stateAt (x:=steps x (15*i+10)) (k:=0) d.mark (measurements j w u).1
  rw [if_pos (by simp [a])]
  exact before (pastAt d) (by omega)

theorem observe (h : Future x (n+1) m) (l : k<m.length) :
    steps x k n=(m[k]?.getD cold).bit := by
  have e := stateAt (q:=m[k]) h (List.getElem?_eq_getElem l)
  rw [←forward_tick,e,List.getElem?_eq_getElem l]
  rfl

theorem label (h : AtLabel x (n+1) i j) :
    steps x (15*i+13) n=even j ∧
    steps x (15*i+16) n=(j==.d) ∧
    steps x (15*i+18) n=(j != .a) := by
  obtain ⟨w,u,d⟩ := h
  obtain ⟨_,p,q,r,l⟩ := measurements j w u
  have read (k : Nat) (h : k<w.length) :
      steps x (15*i+10+k) n=(w[k]?.getD cold).bit := by
    rw [steps_add]
    exact observe d.mark h
  exact ⟨(read 3 (by omega)).trans p,(read 6 (by omega)).trans q,(read 8 l).trans r⟩

theorem parity {a : Bool} (h : AtLabel x (n+1) i (Positive.Weight.value a)) :
    steps x (15*i+18) n=a := by
  rw [(label h).2.2]
  cases a <;> rfl

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Quartet.Sample
