import Rule30.BobbinRelayRailTwinStageTurnGatedBundlePrefix

/-!
Extend the known prefix whenever all candidate continuations agree.
No missing trits are supplied to a checked computation.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

private def appendBit (x n : Nat) (b : Bool) := x % (2^n) ||| (b.toNat <<< n)

private theorem append_ok (x n : Nat) (b : Bool) (i : Nat) (l : i<n+1) :
    (appendBit x n b).testBit i=if i<n then x.testBit i else b := by
  simp only [appendBit,Nat.testBit_or,Nat.testBit_mod_two_pow,Nat.testBit_shiftLeft]
  by_cases u : i<n
  · simp [u,show ¬i≥n by omega]
  have e : i=n := by omega
  subst i
  cases b <;> simp

def extend (p : View) (q : Carry) : View :=
  ⟨p.d+1,appendBit p.o p.d q.opened,appendBit p.h p.d q.bit,tailSet p.candidates⟩

def expose : Nat → View → View
  | 0,p => p
  | k+1,p => match forced p.candidates with
    | none => p
    | some q => expose k (extend p q)

def sweep (p : View) (w : Nat) : Nat → View
  | 0 => p
  | k+1 => expose 4 (move (sweep p w k) (w.testBit k))

variable {x : Tape} {n w l : Nat} {p : View} {q : Carry} {u v : Trace}

theorem Valid.extend (h : Valid x n p) (e : forced p.candidates=some q) :
    Valid x n (Bundle.extend p q) := by
  have g := forced_ok (size _ _ _) h.tail e
  have r : state (passes x p.d) n=q := (List.cons.inj g).1
  constructor
  · intro k l
    change k<p.d+1 at l
    simp only [Bundle.extend,append_ok _ _ _ _ l]
    split
    · exact h.openedAt k (by assumption)
    rw [show k=p.d by omega,r]
  · intro k l
    change k<p.d+1 at l
    simp only [Bundle.extend,append_ok _ _ _ _ l]
    split
    · exact h.hotAt k (by assumption)
    rw [show k=p.d by omega,r]
  change (tailSet p.candidates).testBit (encode (trace (passes x (p.d+1)) n 4))=true
  rw [show trace (passes x (p.d+1)) n 4 =
    (trace (passes x p.d) n 4).tail ++ [state (passes (passes x p.d) 4) n] by rfl]
  exact tail_ok (size _ _ _) h.tail _

theorem Valid.expose (h : Valid x n p) (k : Nat) :
    Valid x n (Bundle.expose k p) := by
  induction k generalizing p with
  | zero => exact h
  | succ k ih =>
    rw [Bundle.expose]
    split
    · exact h
    exact ih (h.extend (by assumption))

theorem more (k : Nat) (p : View) : p.d≤(expose k p).d := by
  induction k generalizing p with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    rw [expose]
    split
    · exact Nat.le_refl _
    apply Nat.le_trans _ (ih _)
    exact Nat.le_succ _

theorem Valid.sweep (h : Valid x n p) (g : Window x n l w.testBit)
    (e : (Bundle.sweep p w l).d<1024) : Valid x (n+l) (Bundle.sweep p w l) := by
  induction l with
  | zero => exact h
  | succ k ih =>
    have t := Nat.lt_of_le_of_lt (more 4 (Bundle.move (Bundle.sweep p w k) (w.testBit k))) e
    have z := ih (fun i a => g i (by omega)) t
    rw [Bundle.sweep,←g k (by omega),←Nat.add_assoc]
    exact (z.move t).expose 4

def check (u v : Trace) (w l : Nat) :=
  let a := sweep (image u) w l
  decide (a.d<1024) && matchesTrace a v

theorem certified (c : check u v w l=true) (h : At x n u) (g : Window x n l w.testBit) :
    At x (n+l) v := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at c
  exact ((Bundle.begin h).sweep g c.1).finish c.2

theorem raised {j r : Nat} (s : Steady pulse pulse w l)
    (c : check u (train pulse v r) w l=true)
    (h : At x n (train pulse u j)) (g : Window x n l w.testBit) :
    At x (n+l) (train pulse v (j+r)) := by
  induction j generalizing x with
  | zero => rw [Nat.zero_add];exact certified c h g
  | succ j ih =>
    obtain ⟨a,b⟩ := At.take (a:=pulse) (b:=train pulse u j) h
    rw [Nat.succ_add,train]
    have z : At x (n+l) pulse := (g.sweep a).trans s.1
    exact z.extend (ih b (g.cycle a s.2))

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle
