import Rule30.CompassPulseRead

/-!
Autonomous repetition. The two branches have different return
times. The zero branch reproduces the complete next installation
and has no precision bound. The other branch recovers every site
down to the chosen lower boundary. No reset is performed externally.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Pulse.Job
open Ruler (frame origin add)
open HeadContact (single Train)
variable (q : Job)

def period := if zero q.a then q.P else q.Q
def value (b n : Nat) := if zero q.a then b+n else b
def stage (b n : Nat) := frame (q.install b) (q.period*n)
def gate (b n : Nat) := frame (q.stage b n) q.K
def result (b n : Nat) := frame (q.gate b n) q.delay

theorem timely : 0<q.delay ∧ q.K+q.delay≤q.period := by
  have a := q.speed
  have b := q.lead
  unfold period
  split <;> omega

theorem next (b n : Nat) :
    q.value b (n+1)=q.value b n+(zero q.a).toNat := by
  unfold value
  cases zero q.a <;> simp [Nat.add_assoc]

theorem stage_succ (b n : Nat) : q.stage b (n+1)=frame (q.stage b n) q.period := by
  rw [stage,Nat.mul_succ,add,stage]

theorem gate_succ (b n : Nat) : q.gate b (n+1)=frame (q.gate b n) q.period := by
  rw [gate,q.stage_succ,←add,Nat.add_comm,add,gate]

theorem enabled (b n : Nat) (z : zero q.a=true) : q.stage b n=q.launch (b+n) := by
  induction n with
  | zero => rw [stage,Nat.mul_zero,origin,q.active b z,Nat.add_zero]
  | succ n ih =>
    rw [q.stage_succ,ih,period,if_pos z,q.advance,Nat.add_assoc]

theorem reset (b s : Nat) (j : Int) (hj : q.low≤j) :
    frame (q.install b) (s+q.Q) j=frame (q.install b) s j := by
  have h : ∀ i, q.low+↑(single.distance (q.i+q.width)+1:Nat)≤i → q.install b i=false := by
    intro i hi
    unfold low Train.ray at hi
    rw [show single.site=0 from rfl] at hi
    exact q.bounded b i (.inr (by omega))
  exact HeadBoundary.returns _ h _ _ hj

theorem restored (b n : Nat) (j : Int) (hj : q.low≤j) :
    q.stage b n j=q.install (q.value b n) j := by
  cases z : zero q.a with
  | true => rw [q.enabled b n z,value,if_pos z,q.active _ z]
  | false =>
    rw [stage,period,if_neg (by simp [z]),value,if_neg (by simp [z])]
    induction n with
    | zero => rw [Nat.mul_zero,origin]
    | succ n ih => rw [Nat.mul_succ,q.reset _ _ _ hj,ih]

theorem input (b n i : Nat) (hi : i<q.a.length) :
    q.stage b n (q.d-2*↑(i+1:Nat))=bit q.a i ∧
    q.stage b n (q.d-2*↑(i+1:Nat)-1)=(bit q.a i && decide ((i+1)%2=0)) := by
  have e := q.reaches
  have u := q.ordering
  unfold K latency at e
  rw [q.restored _ _ _ (by omega),q.restored _ _ _ (by omega)]
  exact q.raw _ i hi

theorem repeat_gate (b n : Nat) (j : Int) (hj : q.low≤j) :
    q.gate b n j=q.decision (q.value b n) j :=
  Ruler.same (q.restored b n) _ _ hj

theorem command (b n : Nat) :
    Socket (q.gate b n) q.r q.w (zero q.a) (parity (q.value b n)) (q.carry (q.value b n)) := by
  have a := q.ordering
  have s := q.socket (q.value b n)
  have h := q.repeat_gate b n
  exact ⟨q.span,(h _ (by omega)).trans s.flag,(h _ (by omega)).trans s.twin,
    fun j l u => (h _ (by omega)).trans (s.dark j l u),
    (h _ (by omega)).trans s.old,(h _ (by omega)).trans s.carry⟩

/-- The same raw B tap cells are used on both branches. The
precision limit on a nonzero word is fixed at installation. -/
theorem registers (b n m : Nat) (h : m≤q.width ∨ zero q.a=true) :
    q.decode (q.gate b n) m=q.value b n%2^m := by
  apply q.decoded
  intro j hj
  rcases h with bound|z
  · obtain ⟨a,c⟩ := q.tap_range j (by omega)
    rw [q.repeat_gate b n _ a,q.bank _ _ a c]
  rw [gate,q.enabled b n z,q.sample,value,if_pos z]

theorem operation (b n m : Nat) (h : m≤q.width ∨ zero q.a=true) :
    let x := q.gate b n
    let y := q.gate b (n+1)
    x q.w=zero q.a ∧ x (q.w+1)=x q.w ∧ x q.r=parity (q.value b n) ∧
      q.result b n q.r=(x q.r ^^ x q.w) ∧ y q.r=q.result b n q.r ∧
      q.decode x m=q.value b n%2^m ∧ q.decode y m=(q.value b n+(x q.w).toNat)%2^m := by
  have a := q.command b n
  have s := q.command b (n+1)
  dsimp only
  rw [a.flag,a.twin,a.old,result,show q.delay=flight q.r q.w from rfl,a.writes.1,s.old,
    q.registers b n m h,q.registers b (n+1) m h,q.next]
  have e : parity (q.value b n+(zero q.a).toNat)=(parity (q.value b n) ^^ zero q.a) := by
    unfold parity
    cases zero q.a
    · simp
    by_cases u : q.value b n%2=0
    · simp [u,show (q.value b n+1)%2≠0 by omega]
    simp [u,show (q.value b n+1)%2=0 by omega]
  exact ⟨rfl,rfl,rfl,rfl,e,rfl,rfl⟩

end Rule30.Rotor.Front.Pair.Compass.Pulse.Job
