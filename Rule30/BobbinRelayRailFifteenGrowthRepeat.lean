import Rule30.BobbinRelayRailFifteenGrowthFlip

/-!
Moving the cut repeatedly by 42 sites. The tail required for each
28-tick interval depends only on the desired future tail. Neither
the pulse count nor the stored bit enters that computation.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Growth.Repeat
open RingScan Carry Shadow.Control Counter
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

def unscan : Trace → Tape → Tape
  | [],x => x
  | q::t,x => unscan t (send q x)

theorem fillSend (q : Carry) (x : Tape) : fill q (send q x)=x := by
  have inj (a b : Tape) (e : send q a=send q b) : a=b := by
    funext i
    induction i using Nat.strongRecOn with
    | ind i ih =>
      have u := congrFun e i
      rw [send,send,carry,carry,(RingScan.signal _ _).1,(RingScan.signal _ _).1,
        sameCarry ih q] at u
      exact Bool.xor_left_inj.mp u
  exact inj _ _ (unpack q _)

theorem packed (t : Trace) (s : Tape) : fillTrace t (unscan t s)=s := by
  induction t generalizing s with
  | nil => rfl
  | cons q t ih => rw [unscan,fillTrace,ih,fillSend]

theorem unpacked (t : Trace) (s : Tape) : unscan t (fillTrace t s)=s := by
  induction t generalizing s with
  | nil => rfl
  | cons q t ih => rw [unscan,fillTrace,unpack,ih]

theorem before (x : Tape) (n k : Nat) :
    drop (steps x k) n=fillTrace (trace (steps x k) n k) (drop x n) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [steps,trace,fillTrace,RingScan.recover,←ih]
    have a := handover (push (steps x k)) n
    rw [RingScan.recover] at a
    rw [a,fillSend]

def stage (s : Tape) := Rec.concat start 42 (unscan (past 28) s)
def plan : Nat → Tape → Tape
  | 0,s => s
  | j+1,s => stage (plan j s)
def toggle (b : Bool) : Nat → Bool
  | 0 => b
  | k+1 => !(toggle b k)

variable {x s : Tape} {i n : Nat} {b : Bool}

theorem advance (l : 2≤n) (h : At x n (Flip.incoming b i)) (v : drop x n=stage s) :
    At (steps x 28) (n+42) (Flip.incoming (!b) (i+2)) ∧
    drop (steps x 28) (n+42)=s := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [Nat.add_comm 2 m] at *
  have w : Window x (m+2) 42 start := fun j hj => (congrFun v j).trans (if_pos hj)
  refine ⟨flipGrowth h w,?_⟩
  rw [before,show m+2+42=m+44 by omega,backwards w (Nat.le_refl _),
    show m+44=m+2+42 by omega,Rec.split,v,stage,Rec.tail,packed]

theorem tick (k : Nat) (l : 2≤n) (h : At x n (Flip.incoming b i)) (v : drop x n=plan k s) :
    At (steps x (28*k)) (n+42*k) (Flip.incoming (toggle b k) (i+2*k)) ∧
    drop (steps x (28*k)) (n+42*k)=s := by
  induction k generalizing x i b n with
  | zero => exact ⟨h,v⟩
  | succ k ih =>
    obtain ⟨a,c⟩ := advance (s:=plan k s) l h v
    have p : toggle (!b) k=toggle b (k+1) := by
      clear ih a c h v
      induction k with
      | zero => rfl
      | succ k ih => rw [toggle,ih];rfl
    rw [show 28*(k+1)=28+28*k by omega,steps_add,show n+42*(k+1)=n+42+42*k by omega,
      show i+2*(k+1)=i+2+2*k by omega,←p]
    exact ih (by omega) a c

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Growth.Repeat
