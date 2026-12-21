import Rule30.BobbinLogicReturnCyclerTwinScanner

/-! The converse computational consequence of a charged register
and a matching carrier. The prefix length of the ordinary write
phase trace determines the five-adic valuation with no time budget
in the input. This is a source-level external reader. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Duo.Cut
open Action (act below rep)
open Drift (Sends)
set_option Elab.async false
set_option maxHeartbeats 1200000

def bump (p d : Digit) : Nat → Digit
  | 0 => p
  | n+1 => bump (p+d) d n

theorem bumped (p : Digit) (u : Tape) (n : Nat) :
    (send p (rep u n)).write=bump p (send 0 u).write n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    rw [rep,send.append,bump]
    change (send (send p u).write (rep u n)).write=_
    rw [ih,Action.translate u p]

def loaded (p : Digit) (u c : Tape) (n : Nat) : State := ⟨p,rep u n++c⟩

variable {u c s : Tape} {p : Digit}

theorem remainder (d : (send 0 u).write≠0) (p : Digit) (c : Tape) (n : Nat) :
    (turn (loaded p u c n)).write=(send p c).write ↔ 5 ∣ n := by
  have r : ∀p d a : Digit, ∀i : Fin 5, d≠0 → (bump p d i.val+a=p+a ↔ i.val=0) := by decide
  have i : (send p (rep u (5*(n/5)))).write=p := by
    have y : act (rep u 5) [p]=[p] := Action.order u _ 1 rfl
    have h := (Scale.copies ⟨y,rfl⟩ (n/5)).1
    rw [←rep.mul,act,List.cons.injEq] at h
    exact h.1
  change (send p (rep u n++c)).write=_ ↔ _
  have a : rep u n=rep u (5*(n/5))++rep u (n%5) := by
    rw [←rep.add,Nat.add_comm,Nat.mod_add_div]
  rw [a,List.append_assoc,send.append]
  change (send (send p (rep u (5*(n/5)))).write (rep u (n%5)++c)).write=_ ↔ _
  rw [i,send.append]
  change (send (send p (rep u (n%5))).write c).write=_ ↔ _
  rw [bumped,Action.translate c,Action.translate c p,Nat.dvd_iff_mod_eq_zero]
  exact r _ _ _ ⟨n%5,Nat.mod_lt _ (by decide)⟩ d

theorem divide (a : Active 5 (p::s) u) (b : Sends (p::s) c (s++[p]) c) (n : Nat) :
    turns (loaded p u c (5*n)) (p::s).length=loaded p u c n := by
  have j : Sends (p::s) (rep u (5*n)) (p::s) (rep u n) := by
    rw [rep.mul]
    exact Scale.copies a.2 _
  have e := j.join b
  have r : p::act (rep u (5*n)++c) (p::s)=(p::s)++[p] := by rw [e.1];rfl
  have v := Scale.closes r
  rw [e.2] at v
  exact v

def quietFor (p : Digit) (u c : Tape) (h n t : Nat) :=
  ∀j<t, (turns (loaded p u c n) (h*j+1)).write=(send p c).write

theorem valuation (a : Active 5 (p::s) u) (b : Sends (p::s) c (s++[p]) c)
    (d : (send 0 u).write≠0) (n t : Nat) :
    quietFor p u c (p::s).length n t ↔ 5^t ∣ n := by
  induction t generalizing n with
  | zero => simp [quietFor]
  | succ t ih =>
    have v : quietFor p u c (p::s).length n (t+1) → 5 ∣ n := by
      intro j
      have e := j 0 (Nat.succ_pos _)
      rw [Nat.mul_zero] at e
      exact (remainder d p c n).mp e
    by_cases g : 5 ∣ n
    · obtain ⟨m,rfl⟩ := g
      have h (j : Nat) :
          turns (loaded p u c (5*m)) ((p::s).length*(j+1)+1)=
          turns (loaded p u c m) ((p::s).length*j+1) := by
        rw [Nat.mul_succ,Nat.add_comm ((p::s).length*j),Nat.add_assoc,turns.add,divide a b]
      constructor
      · intro z
        have e : quietFor p u c (p::s).length m t := by
          intro j k
          rw [←h j]
          exact z _ (Nat.succ_lt_succ k)
        rw [Nat.pow_succ']
        exact Nat.mul_dvd_mul_left 5 ((ih _).mp e)
      · intro z j k
        cases j with
        | zero =>
          rw [Nat.mul_zero]
          exact (remainder d p c (5*m)).mpr (Nat.dvd_mul_right ..)
        | succ j =>
          rw [Nat.pow_succ'] at z
          rw [h]
          exact (ih _).mpr (Nat.dvd_of_mul_dvd_mul_left (by decide) z) j (Nat.lt_of_succ_lt_succ k)
    · apply iff_of_false (fun e => g (v e))
      rw [Nat.pow_succ']
      exact fun e => g (Nat.dvd_trans (Nat.dvd_mul_right ..) e)

theorem sourceRead {h : Nat} (c0 : Charged 5 h) :
    ∃ (p q : Digit) (u c : Tape), ∀ n t,
      (∀ j<t, let w := Energy.literal p (rep u n++c);
               (read w (stamp w (h*j+1))).write=q) ↔ 5^t ∣ n := by
  obtain ⟨s,u,l,⟨p,t,c,rfl,_,b⟩,a,d⟩ := c0
  refine ⟨p,(send p c).write,u,c,?_⟩
  intro n j
  rw [←l,←valuation a b d]
  simp only [quietFor,Fifo.exact,Energy.install,loaded]

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Duo.Cut
