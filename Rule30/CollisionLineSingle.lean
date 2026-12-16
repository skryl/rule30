import Rule30.CollisionLineAlarm

/-! Consecutive X values change exactly one command until
the last threshold. All later inputs install identical programs. -/
namespace Rule30.Collision.Tree.Ranges.Line
open Packet TritLatch
variable {Q : Type}

def diff : Commands → Commands → Nat
  | [],u => u.length
  | u,[] => u.length
  | a::u,b::v => (if a=b then 0 else 1)+diff u v

theorem sameDiff (u : Commands) : diff u u=0 := by
  induction u with
  | nil => rfl
  | cons _ u ih => simp [diff,ih]

theorem oneDiff (m a b : Bool) (u v : Commands) :
    diff (pair m a++u) (pair m b++v)=(if a=b then 0 else 1)+diff u v := by
  cases m <;> cases a <;> cases b <;> simp [pair,diff]

def demand (n : Nat) (w : List Band) := (w.map fun b => if b.1=n+1 then 1 else 0).sum

theorem delta (n : Nat) (w : List Entry) :
    diff (scan n w++[0,1,0]) (scan (n+1) w++[0,1,0])=demand n (w.map band) := by
  induction w with
  | nil => exact sameDiff _
  | cons e w ih =>
    rw [show scan n (e::w)=pair e.moving (lower e.x n)++scan n w by rfl,
      show scan (n+1) (e::w)=pair e.moving (lower e.x (n+1))++scan (n+1) w by rfl,
      List.append_assoc,List.append_assoc,oneDiff,ih,demand,demand,List.map_cons,
      List.map_cons,List.sum_cons,band,lower,lower]
    dsimp only
    congr 1
    by_cases h : e.x.used≤n
    · simp [h,show e.x.used≤n+1 by omega,show e.x.used≠n+1 by omega]
    by_cases l : e.x.used≤n+1
    · simp [show e.x.used=n+1 by omega]
    simp [h,l,show e.x.used≠n+1 by omega]

theorem extra (n : Nat) (a : Band) (w : List Band) :
    demand n (w++[a])=demand n w+(if a.1=n+1 then 1 else 0) := by
  induction w with
  | nil => simp [demand]
  | cons b w ih =>
    simp only [demand,List.map_cons,List.cons_append,List.sum_cons] at *
    rw [ih,Nat.add_assoc]

theorem once (n a d : Nat) :
    demand n (cover a d)=if a≤n+1 ∧ n+1≤a+d then 1 else 0 := by
  induction d generalizing a with
  | zero =>
    simp only [cover,demand,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
    split <;> split <;> omega
  | succ d ih =>
    rw [cover,extra,ih]
    dsimp only
    split <;> split <;> split <;> omega

theorem single (p : Q → Two.Instr Q) (k : Nat) (i : Q) :
    ∃d≤k,∀n,diff (commands p k i n) (commands p k i (n+1))=if n<d then 1 else 0 := by
  obtain ⟨d,l,e⟩ := segment p k i
  refine ⟨d,l,fun n => ?_⟩
  rw [commands,commands,delta,e,once]
  split <;> split <;> omega

theorem patch (p : Q → Two.Instr Q) (k : Nat) (i : Q) (n : Nat) :
    ((encoding (load p k i n)).data []).length=3336+31214*packets p k i := by
  have length (s : Fin 3) (u : Commands) :
      ((encoding (fun _ => (s,u))).data []).length=
        extent (216*u.length)+326*u.length+16 := List.length_ofFn
  unfold load
  rw [length,number,extent]
  change 3320+143*(216*packets p k i)+326*packets p k i+16=_
  omega

theorem patchBound (p : Q → Two.Instr Q) (k : Nat) (i : Q) (n : Nat) :
    ((encoding (load p k i n)).data []).length≤159406+62428*k := by
  rw [patch]
  have h := (linear p k i).1
  omega

end Rule30.Collision.Tree.Ranges.Line
