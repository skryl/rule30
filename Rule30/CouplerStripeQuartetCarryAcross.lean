import Rule30.CouplerStripeQuartetCarryJoin
import Rule30.CouplerStripeQuartetCarryEffect

/-! On one orbit, any two times that disagree at a settled
lower target force repeated splits in every higher controller under
the same time displacement. -/
namespace Rule30.WriteChain.Quartet
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Strip.Head.Train.Compare.Order.Bridge.Bank
  (installed span dest fromTime)

variable {x : Row} {s t P R : Nat} {k l : Int}

theorem Engine.offset (h : Engine x s k P) (n : Nat) (r : P=2^n)
    (d : Nat) (z : ¬2*P ∣ d) (u : Nat) (a : s+setupTime P≤u) :
    ∃i,u≤i ∧ i<u+2*P ∧ Split x x k k i (i+d) := by
  have e := h.source.mixed (h.source.later (t:=s+d) (by omega)) h.residue n r d z
    (fun _ => rfl)
  obtain ⟨j,v,b,w⟩ := e.writes (u-s) (by omega)
  rw [show s+d+j=s+j+d by omega] at w
  exact ⟨s+j,by omega,by omega,w⟩

theorem Engine.distinguishes (h : Engine x s k P)
    (t d : Nat) (l : s+setupTime P≤t)
    (e : target x k t≠target x k (t+d)) : ¬2*P ∣ d := by
  rintro ⟨m,rfl⟩
  apply e
  clear e
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ,←Nat.add_assoc,h.source.targetPeriod h.residue
      (by unfold setupTime at l;omega),←ih]

theorem across (h : Engine x s k P) (g : Engine x t l R)
    (p : P ∣ R) (n : Nat) (r : R=2^n) (u d : Nat) (a : s+setupTime P≤u)
    (e : target x k u≠target x k (u+d)) (v : Nat) (b : t+setupTime R≤v) :
    ∃i,v≤i ∧ i<v+2*R ∧ Split x x l l i (i+d) ∧
      (Retains x l (i+1) ↔ ¬Retains x l (i+d+1)) := by
  have f : ¬2*R ∣ d :=
    fun z => h.distinguishes u d a e (Nat.dvd_trans (Nat.mul_dvd_mul_left 2 p) z)
  obtain ⟨i,c,q,w⟩ := g.offset n r d f v b
  exact ⟨i,c,q,w,w.choose.1⟩

def time (x : Row) (s m : Nat) := fromTime x s m+span m+1+setupTime (span m)

theorem handoff {m n r : Nat} {w : Nat → Bool} {q : Bool}
    (h : installed x s n w q) (a : m<r) (u d : Nat)
    (b : time x s m≤u) (e : target x (dest x s m) u≠target x (dest x s m) (u+d))
    (v : Nat) (l : time x s r≤v) :
    let j : Int := ↑(dest x s r)
    ∃i,v≤i ∧ i<v+2*span r ∧ Split x x j j i (i+d) ∧
      (Retains x j (i+1) ↔ ¬Retains x j (i+d+1)) :=
  across (newEngine h m) (newEngine h r) (Nat.mul_dvd_mul_left 4
    (Nat.pow_dvd_pow 2 (Nat.le_of_lt a))) (r+2)
    (by rw [scale,Nat.pow_succ 2 (r+1),Nat.mul_comm]) u d b e v l

end Rule30.WriteChain.Quartet
