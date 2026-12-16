import Rule30.ForwardLoomBobbinDriftDeposit

/-! The cubic controller drives actual FIFO sweeps, supplies Scale
continuations and replaces Spool's exponential stock with a reserve
that disappears exactly at the last requested round. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Drift
open Action (act below)
set_option Elab.async false

theorem fifo {p q : Digit} {s t : Tape} (w : Tape) (h : p::t=s++[q]) :
    turns ⟨p,convert s t w⟩ s.length=⟨q,w⟩ := by
  have l := congrArg List.length h
  simp only [List.length_cons,List.length_append,List.length_nil] at l
  have a := realizes s t w (by omega)
  rw [Scale.closes (a:=convert s t w) (by rw [a.1,h]),a.2]

theorem arrival_size (p : Digit) (s : Tape) : (Scale.arrival p s).length=s.length := by
  induction s generalizing p with
  | nil => rfl
  | cons q s ih => rw [Scale.arrival,List.length_cons,List.length_cons,ih]

def command (p : Digit) (s w : Tape) := convert (Scale.arrival p s) s w

theorem written (p : Digit) (s w : Tape) : Scale.Front p (command p s w) s w := by
  have a := realizes _ _ w (arrival_size p s)
  exact ⟨a.1,a.2⟩

theorem command_size (p : Digit) (s w : Tape) :
    (command p s w).length≤60*((s.length+1)/2)^3+price s.length*w.length := by
  have a := size _ _ w (arrival_size p s)
  rw [arrival_size] at a
  exact a

theorem compute (op : Scale.Op) (n : Nat) (w : Tape) :
    turns (Scale.start (command 4 (Scale.route op) w) (Scale.denom op*n))
      (Scale.route op).length=Scale.start w (Scale.factor op*n) := by
  unfold Scale.start
  rw [(written ..).run (Scale.many op n).1,(Scale.many op n).2,Scale.release]

def reserve (n : Nat) := control false (Spool.train n)

theorem train_size (n : Nat) : (Spool.train n).length=4*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Spool.train,Action.rep,List.length_append,←Spool.train,ih,Nat.mul_succ,Nat.add_comm]
    rfl

theorem prepared (n : Nat) :
    Spool.Ready (reserve n) n ∧ below (reserve n) (Spool.train n)=[] := by
  have h : Sends (Spool.train n) (reserve n) (flat (Spool.train n).length) [] :=
    erased false _
  rw [train_size,flat,←Spool.full] at h
  exact h

theorem reserve_size (n : Nat) : (reserve n).length≤120*n^3 := by
  have h := cost false (Spool.train n)
  rw [train_size,show (4*n+1)/2=2*n by omega,Nat.mul_pow] at h
  rw [reserve]
  omega

theorem run {u v : Tape} (n : Nat) (a : Spool.safe false u) (b : Spool.safe true v) :
    turns (Spool.entry u v (reserve n)) (4*n)=
      Spool.entry (Spool.westAt u n) (Spool.eastAt v n) [] := by
  rw [(prepared n).1.run a b (Nat.le_refl _),Spool.view,(prepared n).2]

end Rule30.ForwardLoom.Bobbin.Fifo.Drift
