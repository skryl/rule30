import Rule30.PortRemoteEdit

/-!
Translate the layout left by the delay. A fixed receiver observes
only site 21, beginning at tick zero. Its states are waiting, a
countdown of 45 possible lengths, and two latched answers.
-/
namespace Rule30.PortWrite.Remote

inductive State
  | waiting
  | count (remaining : Fin 45)
  | done (bit : Bool)
deriving DecidableEq, Repr

def State.feed : State → Bool → State
  | .waiting, b => if b then .count 44 else .waiting
  | .count ⟨0,_⟩, b => .done b
  | .count ⟨i+1,h⟩, _ => .count ⟨i,by omega⟩
  | .done b, _ => .done b

/-- State after reading the first k ticks (tick k is still unread). -/
def listen (signal : Nat → Bool) : Nat → State
  | 0 => .waiting
  | k+1 => (listen signal k).feed (signal k)

theorem receive {u : Nat → Bool} {t : Nat} (clear : ∀ j<t, u j=false)
    (hit : u t=true) (k : Nat) : listen u (t+46+k)=.done (u (t+45)) := by
  have wait (j : Nat) (hj : j≤t) : listen u j=.waiting := by
    induction j with
    | zero => rfl
    | succ j ih => rw [listen,ih (by omega),clear j (by omega)];rfl
  have count (j : Nat) (hj : j≤44) :
      listen u (t+1+j)=.count ⟨44-j,by omega⟩ := by
    induction j with
    | zero =>
      rw [Nat.add_zero,listen,wait t (by omega),hit]
      rfl
    | succ j ih =>
      rw [← Nat.add_assoc,listen,ih (by omega)]
      simp only [show 44-j=(44-(j+1))+1 by omega]
      rfl
  induction k with
  | zero =>
    rw [Nat.add_zero,show t+46=t+1+44+1 by omega, listen,count 44 (by decide)]
    rfl
  | succ k ih =>
    rw [← Nat.add_assoc,listen,ih]
    rfl

/-- Move the whole layout left by n cells, including the receiver. -/
def shift (x : Row) (n : Nat) : Row := fun i => x (i+n)

theorem run_shift (x : Row) (n t : Nat) (i : Int) :
    run (shift x n) t i=run x t (i+n) := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
    rw [run,run,step,step,ih,ih,ih]
    congr 2 <;> omega

def signal (x : Row) (t : Nat) := run x t 21

/-- Diagnostic only. The receiver samples tick 14 before the intervention. -/
def diagnostic (x : Row) (p : Int) (t : Nat) :=
  if t≤14 then signal x t else run (toggle (run x 14) p) (t-14) 21

variable {x : Row} {n : Nat} {a b c d : Bool}

theorem Layout.literals (h : Layout x n a b c d) :
    x 1=a ∧ x 9=b ∧ x (2*n+15)=c ∧ x (2*n+16)=d := by
  have l := h.launch 17 (by omega)
  have r := h.launch 25 (by omega)
  have u := h.data 2 (by decide)
  have v := h.data 3 (by decide)
  rw [show 2*(n:Int)+13+↑(2:Nat)=2*n+15 by omega] at u
  rw [show 2*(n:Int)+13+↑(3:Nat)=2*n+16 by omega] at v
  refine ⟨l.symm.trans ?_, r.symm.trans ?_, u.symm.trans ?_, v.symm.trans ?_⟩
  all_goals cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem Layout.physical (h : Layout x n a b c d) (hn : Delay n) :
    let y := shift x n
    let w := run y 14 (-1-n)
    w = !(y (1-n) && y (9-n)) ∧ run y (n+14) (-1)=w ∧
    run y (n+37) 21 = if w then y (n+15) else y (n+16) := by
  obtain ⟨l,r,u,v⟩ := h.literals
  simp only [run_shift,shift,Int.sub_add_cancel,show (-1:Int)+n=n-1 by omega,
    show 21+(n:Int)=n+21 by omega,show (n:Int)+15+n=2*n+15 by omega,
    show (n:Int)+16+n=2*n+16 by omega,h.write hn,h.reuse hn,h.read hn,l,r,u,v]
  exact ⟨rfl,trivial,rfl⟩

theorem Layout.receiver (h : Layout x n a b c d) (hn : Delay n) (k : Nat) :
    listen (signal (shift x n)) (n+38+k)=.done (answer a b c d) := by
  have l := hn.long
  have eq (t : Nat) : signal (shift x n) t=run x t (n+21) := by
    rw [signal,run_shift,Int.add_comm]
  have e := receive (u:=signal (shift x n)) (t:=n-8)
    (fun i hi => (eq i).trans ((h.trigger hn).1 i hi))
    ((eq _).trans (h.trigger hn).2) k
  rwa [show n-8+46=n+38 by omega, show n-8+45=n+37 by omega,eq,h.read hn] at e

private theorem shifted_edit (x : Row) (n : Nat) :
    toggle (run (shift x n) 14) (-1-n)=shift (edit x) n := by
  funext i
  simp only [toggle,run_shift,shift,edit,show i= -1-n ↔ i+n= -1 by omega]

theorem Layout.control (h : Layout x n false false c d) (hn : Delay n) (k : Nat) :
    listen (signal (shift x n)) (n+38+k)=.done c ∧
    listen (diagnostic (shift x n) (-1-n)) (n+38+k)=.done d := by
  have l := hn.long
  refine ⟨h.receiver hn k,?_⟩
  have eq (t : Nat) (ht : t≤n) :
      diagnostic (shift x n) (-1-n) t=run x t (n+21) := by
    rw [diagnostic]
    split
    · rw [signal,run_shift,Int.add_comm]
    · rw [shifted_edit,run_shift,Int.add_comm,trigger_unchanged _ _ _ (by omega),
          show 14+(t-14)=t by omega]
  have e := receive (u:=diagnostic (shift x n) (-1-n)) (t:=n-8)
    (fun i hi => (eq i (by omega)).trans ((h.trigger hn).1 i hi))
    ((eq _ (by omega)).trans (h.trigger hn).2) k
  rwa [show n-8+46=n+38 by omega,show n-8+45=n+37 by omega,
       diagnostic,if_neg (by omega),shifted_edit,run_shift,Int.add_comm,
       show n+37-14=n+23 by omega,(h.intervention hn).2] at e

end Rule30.PortWrite.Remote
