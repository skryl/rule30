import Rule30.BobbinRelayRailTwinStageRenew

/-!
A complete positive-time command, from a single live bit to the next
single bit and a restored arbitrary suffix. The repetition count k sets
the speed-measurement distance. Changing the input does not change k.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Renew
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxHeartbeats 7000000
set_option maxRecDepth 8000

def ticks (k : Nat) := 4+2385*k
def span (k : Nat) := 19+3493*k
def load (o : Op) (k : Nat) (s : Tape) :=
  adapter o (Turn.supply k (Repeat.unscan (train pulse [] (159*k)) s))

variable {x s : Tape} {n i k r : Nat} {b : Bool} {o : Op}

theorem advance (hn : 2≤n)
    (h : Primed x n pulse (15*i) (Turn.lead b))
    (d : drop x n=Turn.supply k s) :
    Primed x (n+3493*k) pulse (15*(i+Turn.speed b*k)) (Turn.lead b) ∧
    drop x (n+3493*k)=s := by
  induction k generalizing i n with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact ⟨h,d⟩
  | succ k ih =>
    obtain ⟨w,e⟩ := Stage.unpack (w:=Turn.after) (l:=3493) (s:=Turn.supply k s) d
    have f := ih (by omega) (AndWave.advance hn h w) e
    rw [Nat.mul_succ 3493,Nat.mul_succ (Turn.speed b),
      show n+(3493*k+3493)=n+3493+3493*k by omega,
      show i+(Turn.speed b*k+Turn.speed b)=i+Turn.speed b+Turn.speed b*k by omega]
    exact f

theorem prefixTrain (h : Ahead x n i) (l : r≤i) :
    trace (steps x (15*r)) n (15*r)=train pulse [] r := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le l
  have f := h.1
  rw [Nat.mul_add,steps_add,Nat.add_comm (15*r),Profile.join,reverse_cancel,
    Nat.add_comm r,append_train] at f
  exact (List.append_inj f (by rw [size,train_len];rfl)).2

theorem front (hn : 2≤n) (h : drop x (n+1)=load o k s) :
    Ahead (steps x 4) (n+span k+1) (Turn.speed (o.eval (x n))*k) ∧
    drop (steps x 4) (n+span k+1)=Repeat.unscan (train pulse [] (159*k)) s := by
  obtain ⟨a,d⟩ := release hn h
  have t := advance (k:=k) (i:=0) (by omega) a d
  rw [show n+span k+1=n+20+3493*k by unfold span;omega]
  simp only [Nat.zero_add] at t
  exact ⟨AndWave.exactFront t.1,t.2⟩

theorem execute (hk : 0<k) (hn : 2≤n) (h : drop x (n+1)=load o k s) :
    steps x (ticks k) (n+span k)=o.eval (x n) ∧
    drop (steps x (ticks k)) (n+span k+1)=s := by
  obtain ⟨a,d⟩ := front hn h
  have le (b : Bool) : 159*k≤Turn.speed b*k := by cases b <;> simp [Turn.speed] <;> omega
  have eq (b : Bool) : (159*k != Turn.speed b*k)=b := by
    cases b
    · exact bne_self_eq_false _
    · exact bne_iff_ne.mpr (show 159*k≠160*k by omega)
  have f := forward_sample a (le _)
  rw [eq,run_eq] at f
  rw [ticks,steps_add,show 2385*k=15*(159*k) by omega]
  refine ⟨f,?_⟩
  rw [Repeat.before,prefixTrain a (le _),d,Repeat.packed]

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Renew
