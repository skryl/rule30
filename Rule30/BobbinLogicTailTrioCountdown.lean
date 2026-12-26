import Rule30.BobbinLogicTailTrioTransition

/-! The remaining calendar after any prefix is independent of every
choice made so far. This stronger version of delayed delivery is
needed for an instruction supply that works from every entry state. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Trio.Hold.Control
open HiddenTile.Ivy.Fifo (Word)
open Drift (Sends)
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 18000

inductive Wait : Nat → Tape → Tape → Prop
  | now {u : Tape} : Wait 0 u u
  | step {n : Nat} {u v w : Tape}
      (r : ∀b, Sends (mode b) u (mode b) v)
      (s : Wait n v w) : Wait (n+1) u w

variable {n m : Nat} {a b c d : Tape}

theorem Wait.single (h : ∀i, Sends (mode i) a (mode i) b) : Wait 1 a b :=
  .step h .now

theorem Wait.join (x : Wait n a b) (y : Wait n c d) : Wait n (a ++ c) (b ++ d) := by
  induction x generalizing c d with
  | now => cases y; exact .now
  | step h x ih =>
    cases y with
    | step g y => exact .step (fun i => (h i).join (g i)) (ih y)

theorem Wait.after (x : Wait n a b) (y : Wait m b c) : Wait (n+m) a c := by
  induction x with
  | now => rw [Nat.zero_add]; exact y
  | step h x ih => rw [Nat.succ_add]; exact .step h (ih y)

theorem Wait.cut (x : Wait (n+m) a b) : ∃u, Wait n a u ∧ Wait m u b := by
  induction n generalizing a with
  | zero => exact ⟨a,.now,by rw [Nat.zero_add] at x;exact x⟩
  | succ n ih =>
    rw [Nat.succ_add] at x
    cases x with
    | step r s =>
      obtain ⟨u,j,k⟩ := ih s
      exact ⟨u,.step r j,k⟩

theorem Wait.applies (x : Wait n a b) (w : Word) (l : w.length=n) :
    Sends (trace w) a (trace w) b := by
  induction x generalizing w with
  | now =>
    rw [List.length_eq_zero_iff.mp l]
    exact ⟨rfl,rfl⟩
  | step r s ih =>
    cases w with
    | nil => contradiction
    | cons i w => exact (r i).thenRun (ih w (Nat.succ.inj l))

theorem keep (n : Nat) (v : Tape) : Wait n (pack v) (pack v) := by
  induction n with
  | zero => exact .now
  | succ n ih => exact .step (fun b => parked b _) ih

theorem timerReady (n : Nat) (v : Tape) : Wait n (timer n v) v := by
  induction n using Nat.strongRecOn generalizing v with
  | ind n ih =>
    cases n with
    | zero => rw [timer]; exact .now
    | succ n =>
      have a := ih (n/2) (by omega) start
      have c := ih (n/2) (by omega) stop
      have z := ih (n-n/2) (by omega) v
      have s := (a.join (keep _ (timer (n-n/2) v))).join c
      have r := s.after (.step (fun b => emit b _) z)
      rw [show n/2+(n-n/2+1)=n+1 by omega] at r
      rw [timer]
      exact r

theorem ready (n : Nat) (v : Tape) : Wait n (later n v) v := by
  cases n with
  | zero => rw [later];exact .now
  | succ n =>
    rw [later]
    have a := ((timerReady n start).join (keep n v)).join (timerReady n stop)
    exact a.after (.single (fun b => emit b _))

def empty : Pair := ⟨[],[]⟩
def stack (f g : Pair) : Pair := ⟨f.west ++ g.west,g.east ++ f.east⟩
def defer (m : Nat) (f : Pair) : Pair := ⟨later m f.west,later m f.east⟩
def Standby (n : Nat) (f g : Pair) := Wait n f.west g.west ∧ Wait n f.east g.east

theorem stackLoad (f g : Pair) (u : Tape) : (stack f g).load u = f.load (g.load u) := by
  simp only [Pair.load,stack,List.append_assoc]

theorem stackAssoc (f g k : Pair) : stack (stack f g) k=stack f (stack g k) := by
  simp only [stack,List.append_assoc]

theorem stackEmpty (f : Pair) : stack empty f=f := by
  simp only [empty,stack,List.nil_append,List.append_nil]

theorem Standby.defer (n : Nat) (f : Pair) : Standby n (Control.defer n f) f :=
  ⟨ready _ _,ready _ _⟩

variable {f g x y : Pair}

theorem Standby.cut (r : Standby (n+m) f g) : ∃u, Standby n f u ∧ Standby m u g := by
  obtain ⟨w,j,k⟩ := r.1.cut
  obtain ⟨e,i,o⟩ := r.2.cut
  exact ⟨⟨w,e⟩,⟨j,i⟩,k,o⟩

theorem Standby.join (r : Standby n f g) (s : Standby n x y) :
    Standby n (stack f x) (stack g y) :=
  ⟨r.1.join s.1,s.2.join r.2⟩

theorem Standby.applies (r : Standby n f g) (w : Word) (l : w.length=n)
    (h : Sends (trace w) a (trace w) b) :
    Sends (trace w) (f.load a) (trace w) (g.load b) :=
  (((r.1.applies w l).join h).join (r.2.applies w l))

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Trio.Hold.Control
