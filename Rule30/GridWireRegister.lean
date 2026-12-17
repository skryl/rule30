import Rule30.GridWireBranch

/-!
Four adjacent cells follow the rightmost departure from the periodic
carrier. The rest of the row behind these four cells is arbitrary.
The upper boundary in the calculation is supplied by the actual
periodic region ahead of the departure.
-/
namespace Rule30.Grid.Wire.Register
open Beat (clock bit)

structure Four where
  marker : Bool
  a : Bool
  b : Bool
  c : Bool
deriving DecidableEq, Repr

def read (x : Row) (i : Int) : Four := ⟨x i,x (i-1),x (i-2),x (i-3)⟩
def above (x : Row) (i : Int) (t : Nat) := ∀ j>i,x j=clock t j

def tick (s : Four) (t : Nat) : Four :=
  let u := bit (t%4) ((t+3)%7)
  let v := bit (t%4) ((t+4)%7)
  ⟨localRule s.marker u v,localRule s.a s.marker u,
    localRule s.b s.a s.marker,localRule s.c s.b s.a⟩

def drive (s : Four) (t : Nat) : Nat → Four
  | 0 => s
  | n+1 => tick (drive s t n) (t+n)

theorem advance {x : Row} {i : Int} {t : Nat} (h : above x i t) :
    above (step x) (i+1) (t+1) := by
  intro j l
  rw [←Beat.tick,step,step,h _ (by omega),h _ (by omega),h _ (by omega)]

theorem kept {x : Row} {i : Int} {t : Nat} (h : above x i t) (n : Nat) :
    above (run x n) (i+↑n) (t+n) := by
  induction n with
  | zero => simpa [run] using h
  | succ n ih =>
    rw [run,Int.natCast_succ,←Int.add_assoc,←Nat.add_assoc]
    exact advance ih

theorem update {x : Row} {i : Int} {t : Nat} (h : above x i t)
    (e : (i-↑t)%7=2) : read (step x) (i+1)=tick (read x i) t := by
  simp only [read,step,tick,Int.add_sub_cancel,Int.sub_add_cancel,
    show i+1+1=i+2 by omega,show i+1-2=i-1 by omega,show i+1-3=i-2 by omega,
    show i-1-1=i-2 by omega,show i-2-1=i-3 by omega,show i-2+1=i-1 by omega,
    h (i+1) (by omega),h (i+2) (by omega),clock,
    show ((i+1)%7).toNat=(t+3)%7 by omega,show ((i+2)%7).toNat=(t+4)%7 by omega]

/-- No assumption on the cells below the register, even during
a delayed start. -/
theorem transfer {x : Row} {i : Int} {t : Nat} (h : above x i t)
    (e : (i-↑t)%7=2) (n : Nat) :
    read (run x n) (i+↑n)=drive (read x i) t n := by
  induction n with
  | zero => simp [run,drive]
  | succ n ih =>
    rw [run,drive,Int.natCast_succ,←Int.add_assoc,update (kept h _) (by omega),ih]

theorem adds (s : Four) (t m n : Nat) :
    drive s t (m+n)=drive (drive s t m) (t+m) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [←Nat.add_assoc,drive,ih,drive,Nat.add_assoc]

theorem shift (s : Four) (m t n : Nat) :
    drive s (112*m+t) n=drive s t n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [drive,drive,ih,tick,tick,show (112*m+t+n)%4=(t+n)%4 by omega,
      show (112*m+t+n+3)%7=(t+n+3)%7 by omega,show (112*m+t+n+4)%7=(t+n+4)%7 by omega]

theorem cycle {s : Four} (h : drive s 0 112=s) (m : Nat) :
    drive s 0 (112*m)=s := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Nat.mul_succ,adds,ih,Nat.zero_add]
    exact (shift s m 0 112).trans h

theorem after {s : Four} (h : drive s 0 112=s) (m n : Nat) :
    drive s 0 (112*m+n)=drive s 0 n := by
  rw [adds,cycle h,Nat.zero_add]
  exact shift s m 0 n

end Rule30.Grid.Wire.Register
