import Rule30.CompassGrowthCounterRaceReboundOrders

/-!
One signed position and finite control. Move at unit speed
while displacement remains, then wait for the deadline of
the current instruction.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Rebound

structure Watch where
  pc : Pc
  j : Int
  wait : Fin 1162
  rest : {d : Int // -1161≤d ∧ d≤1161}
  deriving DecidableEq,Repr

def pending (pc : Pc) (j : Int) (k : Nat) (d : Int) : Watch :=
  ⟨pc,j,⟨min 1161 k,by omega⟩,⟨max (-1161) (min 1161 d),by omega⟩⟩

def mark (pc : Pc) (j : Int) := pending pc j 0 0

def stride (d : Int) := if d<0 then -1 else if d=0 then 0 else (1:Int)

def act (j : Int) (o : Order) :=
  let v := stride o.displacement
  pending o.pc (j+v) (o.lag-1) (o.displacement-v)

def tick (w : Watch) (z : Row) :=
  if w.wait.val=0 then act w.j (issue w.pc w.j z)
  else act w.j ⟨w.pc,w.wait.val,w.rest.val⟩

def watch : Watch → Row → Nat → Watch
  | w,_,0 => w
  | w,z,n+1 => watch (tick w z) (step z) n

theorem speed (w : Watch) (z : Row) :
    w.j-1≤(tick w z).j ∧ (tick w z).j≤w.j+1 := by
  unfold tick
  split <;> dsimp [act,pending,stride] <;> (repeat' split) <;> omega

theorem plus (w : Watch) (z : Row) (n k : Nat) :
    watch w z (n+k)=watch (watch w z n) (run z n) k := by
  induction n generalizing w z with
  | zero => rw [Nat.zero_add,watch,run]
  | succ n ih =>
    rw [Nat.succ_add,watch,watch,ih]
    rw [show run z (n+1)=run (step z) n by rw [Nat.add_comm,run_add];rfl]

variable {pc pc' : Pc} {j j' d : Int} {z : Row} {k : Nat}

theorem residual (l : -↑(k+1:Nat)≤d) (r : d≤↑(k+1:Nat)) :
    -↑k≤d-stride d ∧ d-stride d≤↑k := by
  unfold stride
  split <;> (try split) <;> omega

theorem pause (pc : Pc) (j : Int) (z : Row) (a : k≤1161) (l : -↑k≤d) (r : d≤↑k) :
    watch (pending pc j k d) z k=mark pc (j+d) ∧
    ∀n<k,(watch (pending pc j k d) z n).wait.val≠0 := by
  induction k generalizing d j z with
  | zero =>
    rw [show d=0 by omega,Int.add_zero]
    exact ⟨rfl,fun n h => by omega⟩
  | succ k ih =>
    have g : tick (pending pc j (k+1) d) z=
        pending pc (j+stride d) k (d-stride d) := by
      simp [tick,pending,act,Nat.min_eq_right a,
        Int.min_eq_right (by omega : d≤1161),Int.max_eq_right (by omega : -1161≤d)]
    obtain ⟨u,v⟩ := residual l r
    obtain ⟨s,w⟩ := ih (j+stride d) (step z) (by omega) u v
    constructor
    · rw [watch,g,s,show j+stride d+(d-stride d)=j+d by omega]
    intro n h
    cases n with
    | zero => dsimp [watch,pending];omega
    | succ n => rw [watch,g];exact w _ (by omega)

theorem Follows.bounds (f : Follows pc j z pc' j' k) : 0<k ∧ k≤1161 := by
  obtain ⟨d,e,_⟩ := f
  have h := bounded pc j z
  rw [e] at h
  exact ⟨h.1,h.2.1⟩

theorem Follows.actual (f : Follows pc j z pc' j' k) :
    watch (mark pc j) z k=mark pc' j' ∧
    ∀n,0<n → n<k → (watch (mark pc j) z n).wait.val≠0 := by
  obtain ⟨d,e,rfl⟩ := f
  have h := bounded pc j z
  rw [e] at h
  dsimp [Valid] at h
  cases k with
  | zero => omega
  | succ k =>
    have g : tick (mark pc j) z=pending pc' (j+stride d) k (d-stride d) := by
      change act j (issue pc j z)=_
      rw [e];rfl
    obtain ⟨v,w⟩ := residual h.2.2.1 h.2.2.2
    obtain ⟨r,p⟩ := pause pc' (j+stride d) (step z) (by omega) v w
    constructor
    · rw [watch,g,r,show j+stride d+(d-stride d)=j+d by omega]
    intro n l a
    cases n with
    | zero => omega
    | succ n => rw [watch,g];exact p _ (by omega)

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Rebound
