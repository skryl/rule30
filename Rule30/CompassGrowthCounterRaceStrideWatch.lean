import Rule30.CompassGrowthCounterRaceStride

/-!
Only u is unbounded in the observer. Every lane has a fixed
local velocity. Between instruction visits the lane and the
remaining bounded delay completely determine the motion.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Stride

structure Watch where
  pc : March.Label
  fresh : Bool
  lane : Lane
  wait : Fin 831
  u : Int
  deriving DecidableEq,Repr

structure View where
  reader : Watch
  panel : Row

def pending (pc : March.Label) (f : Bool) (d : Lane) (k : Nat) (u : Int) : Watch :=
  ⟨pc,f,if k=0 then .dock else d,⟨min k 830,by omega⟩,u⟩

def mark (pc : March.Label) (f : Bool) (u : Int) := pending pc f .dock 0 u

def spend (o : Order) (u : Int) (z : Row) : View :=
  ⟨pending o.pc o.fresh o.lane (o.lag-1) (u+speed o.lane),move o.lane z⟩

def tick (v : View) : View :=
  let w := v.reader
  if w.wait.val=0 then spend (issue w.pc w.fresh w.u v.panel) w.u v.panel
  else spend ⟨w.pc,w.fresh,w.lane,w.wait.val⟩ w.u v.panel

def watch : View → Nat → View
  | v,0 => v
  | v,k+1 => watch (tick v) k

theorem plus (v : View) (k n : Nat) :
    watch v (k+n)=watch (watch v k) n := by
  induction k generalizing v with
  | zero => rw [Nat.zero_add,watch]
  | succ k ih => rw [Nat.succ_add,watch,watch,ih]

def travel (u : Int) (d : Lane) (k : Nat) := u+speed d*↑k
def age (a : Nat) (d : Lane) (k : Nat) := a+carry d*k

variable {k n : Nat}

private theorem traveled (u : Int) (d : Lane) (k : Nat) :
    travel (u+speed d) d k=travel u d (k+1) := by
  unfold travel
  rw [Int.natCast_add,Int.natCast_one,Int.mul_add,Int.mul_one]
  omega

private theorem aged (a : Nat) (d : Lane) (k : Nat) :
    age (a+carry d) d k=age a d (k+1) := by
  unfold age
  rw [Nat.mul_succ]
  omega

theorem pause (pc : March.Label) (f : Bool) (d : Lane) (u : Int) (z : Row) (a : Nat)
    (l : k≤830) (b : n≤k) :
    watch ⟨pending pc f d k u,frame z a⟩ n=
      ⟨pending pc f d (k-n) (travel u d n),frame (run z n) (age a d n)⟩ := by
  induction n generalizing k u z a with
  | zero => simp [watch,travel,age,run]
  | succ n ih =>
    rw [watch,tick]
    simp only [pending,Nat.min_eq_left l,if_neg (show k≠0 by omega),spend,exact]
    rw [show k-(n+1)=k-1-n by omega,←traveled,←aged,
      show run z (n+1)=run (step z) n by rw [Nat.add_comm,run_add];rfl]
    exact ih (u+speed d) (step z) (a+carry d) (by omega) (by omega)

variable {pc : March.Label} {f : Bool} {u : Int} {z : Row} {a : Nat} {o : Order}

theorem depart (e : issue pc f u (frame z a)=o) (l : 0<n) (b : n≤o.lag) :
    watch ⟨mark pc f u,frame z a⟩ n=
      ⟨pending o.pc o.fresh o.lane (o.lag-n) (travel u o.lane n),
       frame (run z n) (age a o.lane n)⟩ := by
  have g := (bounded pc f u (frame z a)).2
  rw [e] at g
  cases n with
  | zero => omega
  | succ n =>
    rw [watch,show o.lag-(n+1)=o.lag-1-n by omega,←traveled,←aged,
      show run z (n+1)=run (step z) n by rw [Nat.add_comm,run_add];rfl]
    change watch (spend (issue pc f u (frame z a)) u (frame z a)) n=_
    rw [e,spend,exact]
    exact pause _ _ _ _ _ _ (by omega) (by omega)

theorem progress (e : issue pc f u (frame z a)=o) :
    watch ⟨mark pc f u,frame z a⟩ o.lag=
      ⟨mark o.pc o.fresh (travel u o.lane o.lag),frame (run z o.lag) (age a o.lane o.lag)⟩ ∧
    ∀n,0<n → n<o.lag → (watch ⟨mark pc f u,frame z a⟩ n).reader.wait.val≠0 := by
  have g := (bounded pc f u (frame z a)).1
  rw [e] at g
  constructor
  · rw [depart e g (Nat.le_refl _),Nat.sub_self]
    rfl
  intro n l b
  rw [depart e l (Nat.le_of_lt b)]
  dsimp [pending]
  omega

def boot (z : Row) : View := ⟨pending .checkY false .dock 25 (-2),frame z 0⟩

theorem launch (z : Row) :
    watch (boot z) 25=⟨mark .checkY false (-2),frame (run z 25) 0⟩ := by
  rw [boot,pause _ _ _ _ _ _ (by decide) (by decide)]
  rfl

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Stride
