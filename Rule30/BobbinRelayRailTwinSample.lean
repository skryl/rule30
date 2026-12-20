import Rule30.BobbinRelayRailTwinAdvance

/-!
Two physical probes on a single unmodified Rule 30 orbit. At each
cut the first low on the forward side and first high on the inverse
side locate the exact ends of the train. These probes are scheduled,
and a sample outside the indicated range has no specified value.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

variable {x : Tape} {n r a b : Nat}

theorem forward_tick (x : Tape) (n t : Nat) :
    (state (push (steps x t)) (n+1)).bit=steps x t n :=
  congrFun (RingScan.recover _) _

theorem forward_end (h : Ahead x (n+1) a) :
    steps x (15*a) n=false := by
  rw [←forward_tick,h.2];rfl

theorem forward_before (h : trace (steps x (15*a)) (n+1) (15*a)=train pulse [] a)
    (l : r<a) : steps x (15*r) n=true := by
  induction a with
  | zero => omega
  | succ a ih =>
    have p : trace (steps x (15*a+15)) (n+1) (15+15*a)=pulse ++ train pulse [] a := by
      rw [Nat.add_comm 15 (15*a),←Nat.mul_succ]
      exact h
    rw [Profile.join,steps_add,reverse_cancel] at p
    obtain ⟨e,f⟩ := List.append_inj p (size _ _ 15)
    by_cases k : r=a
    · subst r
      have z := Profile.join (steps (steps x (15*a)) 15) (n+1) 14 1
      rw [show 14+1=15 from rfl,e,show steps (steps x (15*a)) 15=
          steps (push (steps x (15*a))) 14 from steps_add _ 1 14,
          reverse_cancel] at z
      change pulse.take 14 ++ [hot]=_ at z
      have u := (List.append_inj z.symm (size _ _ 14)).2
      rw [←forward_tick,(List.cons.inj u).1];rfl
    exact ih f (by omega)

theorem forward_sample (h : Ahead x (n+1) a) (l : r≤a) :
    atTime x (15*r) n=(r != a) := by
  rw [run_eq]
  by_cases t : r=a
  · subst r;simp [forward_end h]
  simp [forward_before h.1 (show r<a by omega),t]

theorem rear_sample (h : At x (n+1) (Short.line b)) (l : r≤b) :
    passes x (15*r+1) n=(r==b) := by
  induction r generalizing x b with
  | zero =>
    change (state x (n+1)).bit=_
    cases b with
    | zero =>
      have e : state x (n+1)=hot := (List.cons.inj h).1
      rw [e];rfl
    | succ b =>
      have e : state x (n+1)=cold := (List.cons.inj (Short.extra h).1).1
      rw [e];rfl
  | succ r ih =>
    cases b with
    | zero => omega
    | succ b =>
      rw [show 15*(r+1)+1=15+(15*r+1) by omega,passes_add,ih (Short.extra h).2 (by omega)]
      by_cases j : r=b <;> simp [j]

theorem both (h : Ahead x (n+1) a) (g : At x (n+1) (Short.line b))
    (l : r≤a) {s : Nat} (v : s≤b) (bound : 15*s≤n) :
    atTime x (15*r) n=(r != a) ∧
    atTime x (date (n+1) (15*s+1)) n=(s==b) ∧
    atTime x (2^(n+1)+15*r) n=(r != a) := by
  refine ⟨forward_sample h l,(observe _ _ _ _ (by omega) (by omega)).trans
    (rear_sample g v),?_⟩
  rw [Nat.add_comm,run_eq,cyclic _ _ _ _ (by omega),←run_eq]
  exact forward_sample h l

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin
