import Rule30.PentaTollSwiftBootSoloCount

/-! Exact prefix identity and finite tests for the growing queue.
The suffix on the left is determined by the past western lamps.
All entries on the right are input letters or observed emissions. -/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Grow
open FIFO (segment)
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1400000

def sent (x : Row) : Nat → List Bool
  | 0 => []
  | j+1 => sent x j++send x j
def Balance (x : Row) (seed : List Bool) (j : Nat) :=
  segment (seen x) 0 j++pending x seed j=seed++sent x j

variable {x : Row} {seed : List Bool} {m n : Nat}

theorem Valid.balance (v : Valid x seed 0 n) : Balance x seed n := by
  induction n with
  | zero => simp [Balance,segment,sent,pending]
  | succ n ih =>
    have e := ih (fun j l u=>v j l (by omega))
    have g := v n (by omega) (by omega)
    rw [Balance] at e
    rw [Balance,FIFO.merge _ 0 n 1,Nat.zero_add,sent,←List.append_assoc seed,←e,pending,
      List.append_assoc,List.append_assoc]
    apply congrArg (fun w=>segment (seen x) 0 n++w)
    cases p : pending x seed n with
    | nil => simp [p] at g
    | cons b w =>
      rw [p,List.head?_cons,Option.some.injEq] at g
      rw [g];rfl

theorem exactOrder (x : Row) (seed : List Bool) (l : 0<seed.length) (n : Nat) :
    Valid x seed 0 n ↔ ∀j,j≤n → Balance x seed j := by
  constructor
  · exact fun v j t=>Valid.balance (fun i b u=>v i b (by omega))
  intro h j _ k
  have e := h j (by omega)
  have g := h (j+1) (by omega)
  rw [Balance] at e
  rw [Balance,FIFO.merge _ 0 j 1,Nat.zero_add,sent,←List.append_assoc seed,←e,
      List.append_assoc,List.append_assoc] at g
  have r := List.append_cancel_left g
  have f := positive x seed l j
  cases q : pending x seed j with
  | nil => simp [q] at f
  | cons b w =>
    rw [q,segment,List.cons_append,List.cons_append,List.cons.injEq] at r
    exact congrArg some r.1.symm

theorem Ordered.ledger (h : Live x) (v : Ordered x m n) (j : Nat) (l : j≤n) :
    segment (seen x) 0 (cut m j)++word (m+j)=word m++sent x (cut m j) := by
  have f := (exactOrder x (word m) (by rw [size];omega) _).mp v _ (monotone m l)
  rw [Balance,v.snapshot h j l] at f
  exact f

theorem agree {u v : Nat → Bool} (k d : Nat) (e : ∀j,k≤j → j<k+d → u j=v j) :
    segment u k d=segment v k d := by
  induction d generalizing k with
  | zero => rfl
  | succ d ih =>
    rw [segment,segment,e k (by omega) (by omega),ih (k+1) (by intros;apply e <;> omega)]

def Trial (p : Profile) (w : List Bool) (m n : Nat) :=
  Complete (p.trial (cut m n) false w) m n

theorem trial_iff (p : Profile) (w : List Bool) (m n : Nat) :
    Trial p w m n ↔ Ordered (p.raw false w) m n := by
  rw [(generations (live _ _ _) m n).1]
  have e (k : Nat) (l : k<n) :
      Round (p.trial (cut m n) false w) m k ↔ Round (p.raw false w) m k := by
    have z := monotone m (show k+1≤n by omega)
    rw [cut] at z
    rw [Round,Round,agree (u:=seen (p.trial (cut m n) false w)) (v:=seen (p.raw false w))
      (cut m k) (m+k+1) (fun j _ u=>p.finite _ _ _ _ (by omega))]
  exact ⟨fun h k l=>(e k l).mp (h k l),fun h k l=>(e k l).mpr (h k l)⟩

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Grow
