import Rule30.BobbinRelayCounterCompact

/-!
The table-specialized program uses at most a cubic number of
stationary turns, with no factor for the number of labels. A
rejected proposal never changes a carried bit at a boundary.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Counter.Compact
open Two
open Two.Paths (Path Atom)
open Two.Ray (Table Label State)
open HiddenTile.Holly
open HiddenTile.Holly.Home
open HiddenTile.Holly.Home.Serial (Codebook)
set_option Elab.async false

variable {m j k n : Nat} {q : Label m} {v : Atom m → Bool} {p : Table m}

def work (p : Table m) (q : Label m) (v : Atom m → Bool) (j : Nat) : Codebook :=
  reset :: Pages.swap :: intake :: apply p q v j
def stage (p : Table m) (q : Label m) (v : Atom m → Bool) (j : Nat) :=
  work p q v j ++ [release]
def stages (p : Table m) (q : Label m) (v : Atom m → Bool) : Nat → Codebook
  | 0 => []
  | n+1 => stages p q v n ++ stage p q v n
def clock (p : Table m) (q : Label m) (n : Nat) :=
  (stages p q (fun _ => false) n).length
def program (p : Table m) (s : State m) (n : Nat) := stages p s.pc (readout p s) n

theorem step (p : Table m) (s : State m) (j : Nat) :
    eval (stage p s.pc (readout p s) j) (mark (before p s j))=mark (actual p s j) := by
  simp only [stage,join,work,eval,prime,Pages.pair,enter,effect,verified,answer]

theorem done (p : Table m) (s : State m) (n : Nat) :
    eval (stages p s.pc (readout p s) n) (mark .low)=mark (before p s n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [stages,join,ih,step];rfl

theorem apply_length (p : Table m) (q : Label m) (v z : Atom m → Bool) (j : Nat) :
    (apply p q v j).length=(apply p q z j).length := by
  simp only [apply,List.length_flatMap,block,List.length_append,attempt,List.length_cons,
    checks,List.length_map]

theorem timing (p : Table m) (q : Label m) (v : Atom m → Bool) (n : Nat) :
    (stages p q v n).length=clock p q n := by
  unfold clock
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [stages,stage,work,List.length_append,List.length_cons,ih,
      apply_length p q v (fun _ => false) n]

theorem elapsed (p : Table m) (q : Label m) (v : Atom m → Bool) (j : Nat) :
    clock p q (j+1)=clock p q j+(work p q v j).length+1 := by
  rw [←timing p q v (j+1),stages,stage,List.length_append,List.length_append,timing,
    List.length_singleton,Nat.add_assoc]

theorem bound (p : Table m) (q : Label m) (v : Atom m → Bool) (j : Nat) :
    (apply p q v j).length≤3*((j+2)*(j+3)) := by
  have r (ws : List (Path m)) :
      (ws.flatMap (fun w => block v (reduce (trial q w)))).length≤6*ws.length := by
    induction ws with
    | nil => simp
    | cons w ws ih =>
      have a : (block v (reduce (trial q w))).length≤6 := by
        simp only [block,attempt,checks,List.length_append,List.length_cons,List.length_map,
          List.length_nil]
        have e := four (trial q w)
        omega
      rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ]
      omega
  refine Nat.le_trans (r _) ?_
  have g := small p q j
  omega

theorem cubic (p : Table m) (q : Label m) (n : Nat) :
    clock p q n+6≤(n+1)*(n+2)*(n+3)+4*n := by
  induction n with
  | zero => exact Nat.le_refl 6
  | succ n ih =>
    rw [elapsed p q (fun _=>false),work]
    simp only [List.length_cons]
    have g := bound p q (fun _=>false) n
    rw [Nat.mul_assoc (n+1) (n+2) (n+3)] at ih
    rw [show n+1+1=n+2 by omega,show n+1+2=n+3 by omega,show n+1+3=n+4 by omega,
      Nat.mul_comm ((n+2)*(n+3)) (n+4),show n+4=n+1+3 by omega,
      Nat.add_mul (n+1) 3 ((n+2)*(n+3))]
    omega

theorem safe (p : Table m) (q : Label m) (v : Atom m → Bool) (j : Nat) :
    Quiet (apply p q v j) := by
  intro f h i z
  obtain ⟨w,_,u⟩ := List.mem_flatMap.mp h
  generalize reduce (trial q w)=d at u
  simp only [block,attempt,checks,List.mem_append,List.mem_cons,List.mem_map,
    List.not_mem_nil,or_false] at u
  rcases u with (rfl|⟨a,_,rfl⟩)|rfl
  · unfold launch;split <;> first | exact z | decide
  · unfold query;split
    · generalize d.need=b;cases b <;> decide
    exact z
  unfold record;split
  · generalize d.out=r;cases r <;> decide
  exact z

theorem working (p : Table m) (q : Label m) (v : Atom m → Bool) (r : Result) (j : Nat) :
    ∀k>0,Serial.value (work p q v j) (mark r) k≠4 := by
  intro k l
  match k with
  | 0 => contradiction
  | 1 => change reset (mark r)≠4;cases r <;> decide
  | 2 => change Pages.swap (reset (mark r))≠4;cases r <;> decide
  | k+3 =>
    change Serial.value (apply p q v j) (intake (Pages.swap (reset (mark r)))) k≠4
    rw [prime,Pages.pair,enter]
    exact silent (safe _ _ _ _) (by cases r <;> decide) k

end Rule30.ForwardLoom.Bobbin.Relay.Counter.Compact
