import Rule30.DoubleTapeThreeSafe

/-!
A transparent delimiter and one payload instruction at a time. The
payload can be any stationary debit or ordinary 404-tick key. The
delimiter is an identity on all three states. The payload receives the
actual returned trit and retains its full trace and arbitrary duration.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Safe
open Rotor.Front.Pulse (eventuallyRepeats)
set_option Elab.async false

def slots (m : Nat) := 3*m+3
def wait (m : Nat) := 404*(3*m+2)
def fits (m : Nat) (p : Cycle.Stream) := ∀ i, 807+(p i).period≤1212*m
def wrap (m : Nat) (p : Cycle.Stream) : Cycle.Stream := fun i =>
  let k := i%slots m
  if k≤3*m then .key (word k)
  else if k=3*m+1 then .key 1 else p (i/slots m)
def period (m : Nat) (p : Cycle.Stream) (i : Nat) := wait m+(p i).period
def input (m : Nat) (p : Cycle.Stream) (q : State) := Cycle.input (wrap m p) q
def Site (m : Nat) (p : Cycle.Stream) (i : Nat) (x : Row) (q : State) :=
  Cycle.Ready (wrap m p) (slots m*i) x q
def clock (m : Nat) (p : Cycle.Stream) : Nat → Nat
  | 0 => 0
  | i+1 => clock m p i + period m p i

variable {p : Cycle.Stream} {m n i j t : Nat} {x : Row} {q : State}

theorem slots_pos (m : Nat) : 0<slots m := by unfold slots;omega

theorem start (m : Nat) (p : Cycle.Stream) (q : State) : Site m p 0 (input m p q) q :=
  Cycle.start _ _

theorem key (m : Nat) (p : Cycle.Stream) (i j : Nat) (le : j≤3*m) :
    wrap m p (slots m*i+j)=.key (word j) := by
  have lt : j<slots m := by unfold slots;omega
  simp only [wrap,Nat.mul_add_mod,Nat.mod_eq_of_lt lt,if_pos le]

theorem restore (m : Nat) (p : Cycle.Stream) (i : Nat) :
    wrap m p (slots m*i+(3*m+1))=.key 1 := by
  have lt : 3*m+1<slots m := by unfold slots;omega
  simp only [wrap,Nat.mul_add_mod,Nat.mod_eq_of_lt lt,if_neg (by omega : ¬3*m+1≤3*m),if_pos]

theorem payload (m : Nat) (p : Cycle.Stream) (i : Nat) :
    wrap m p (slots m*i+(3*m+2))=p i := by
  have lt : 3*m+2<slots m := by unfold slots;omega
  simp only [wrap,Nat.mul_add_mod,Nat.mod_eq_of_lt lt,if_neg (by omega : ¬3*m+2≤3*m),
    if_neg (by omega : ¬3*m+2=3*m+1),Nat.mul_add_div (slots_pos m),Nat.div_eq_of_lt lt,Nat.add_zero]

theorem Site.here (h : Site m p i x q) : Here (3*m) x q :=
  ofReady h (key m p i)

private theorem three (q : State) : next 0 (next 0 (next 0 q))=q := by
  decide +revert +kernel

private theorem two (q : State) : next 1 (next 1 q)=q := by
  decide +revert +kernel

private theorem identity (m : Nat) (q : State) :
    next 1 (state word q (3*m+1))=q := by
  induction m with
  | zero => exact two q
  | succ m ih =>
    rw [show 3*(m+1)+1=3*m+1+1+1+1 by omega,state,state,state]
    simp only [word,Nat.succ_ne_zero,if_false]
    rw [three]
    exact ih

theorem Site.leave (h : Site m p i x q) :
    Cycle.Ready (wrap m p) (slots m*i+(3*m+2)) (run x (wait m)) q := by
  have a (j : Nat) (le : j≤3*m+1) : Cycle.Ready (wrap m p)
      (slots m*i+j) (run x (404*j)) (state word q j) := by
    induction j with
    | zero => exact h
    | succ j ih =>
      have b := (ih (by omega)).step.2
      rw [key _ _ _ _ (by omega),Op.period,Op.next] at b
      rw [Nat.mul_succ,run_add,←Nat.add_assoc,state]
      exact b
  have v := (a _ (Nat.le_refl _)).step.2
  rw [restore,Op.period,Op.next,identity,←Nat.add_assoc,←run_add,←Nat.mul_succ] at v
  exact v

theorem Site.step (h : Site m p i x q) :
    (p i).Trace (run x (wait m)) q ∧
    Site m p (i+1) (run x (period m p i)) ((p i).next q) := by
  have a := h.leave.step
  rw [payload,←run_add] at a
  rw [Site,Nat.mul_succ,show slots m*i+slots m=slots m*i+(3*m+2)+1 by unfold slots;omega]
  exact a

theorem Site.exact (h : Site m p i x q) (b : fits m p) (lt : t<period m p i) :
    (alarm (3*m)).fires (run x t) ↔ t=0 ∧ q=0 :=
  h.here.exact h.step.2.here (by unfold period wait;have := b i;omega) lt

theorem execute (m : Nat) (p : Cycle.Stream) (q : State) (i : Nat) :
    Site m p i (run (input m p q) (clock m p i)) (Cycle.state p q i) := by
  induction i with
  | zero => exact start _ _ _
  | succ i ih =>
    rw [clock,run_add,Cycle.state]
    exact ih.step.2

theorem periodic (m : Nat) (p : Cycle.Stream) (q : State) (a d : Nat) (pos : 0<d)
    (e : ∀ i, a≤i → p (i+d)=p i) : eventuallyRepeats (input m p q) := by
  apply Cycle.periodic (wrap m p) q (slots m*a) (slots m*d) (Nat.mul_pos (slots_pos _) pos)
  intro i hi
  have le : a≤i/slots m := (Nat.le_div_iff_mul_le (slots_pos _)).mpr (by rwa [Nat.mul_comm])
  simp only [wrap,Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ (slots_pos m),e _ le]

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Safe
