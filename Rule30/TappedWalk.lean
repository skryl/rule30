import Rule30.TappedStream

/-!
On a single moving row, operate the overlapping triples
(0,1,2), (2,3,4), (4,5,6), ... . The D output becomes the next
selector A at its exact writing tick. Reading starts at tick zero,
and no start times or waits are supplied as input.
-/
namespace Rule30.Ruler.Tapped.Flow

def period (j : Nat) := ruler.spacing (2*j)
def address (j : Nat) := ruler.fromSite (2*j)
def other (j : Nat) := ruler.fromSite (2*j+1)
def observe (x : Row) (j : Nat) : View := fun n =>
  let y := frame x (period j*n)
  (y (address j),y (other j),y (address (j+1)))
def inspect (x : Row) (j : Nat) := decision (observe x j)
def duration (x : Row) (j : Nat) := period j*(inspect x j).cost

def arrival (x : Row) : Nat → Nat
  | 0 => 0
  | j+1 =>
    let t := arrival x j
    t+duration (frame x t) j

def state (x : Row) (j : Nat) := frame x (arrival x j)
def issue (x : Row) (j : Nat) := inspect (state x j) j
def ready (x : Row) (j : Nat) := frame (state x j) (period j*(issue x j).wait)

theorem online {x y : Row} {j : Nat}
    (h : ∀ n ≤ 10, observe x j n=observe y j n) :
    inspect x j=inspect y j := causal h

theorem state_zero (x : Row) : state x 0=x := origin x
theorem state_step (x : Row) (j : Nat) :
    state x (j+1)=frame (state x j) (duration (state x j) j) := by
  rw [state,arrival,add];rfl

theorem order (j : Nat) : address (j+1)<other j ∧ other j<address j := by
  unfold address other
  exact ⟨Tapped.order _ (by omega),Tapped.order _ (by omega)⟩

theorem unbounded (j : Nat) : address j < -(2*(j:Int)) := by
  have a := ruler.distance (2*j)
  unfold address Engine.fromSite site
  omega

theorem freq (j : Nat) : period j=384*4^j := by
  rw [period,spacing,Nat.pow_mul]

theorem doubling (j : Nat) : period (j+1)=period j*4 := by
  rw [freq,freq,Nat.pow_succ,Nat.mul_assoc]

def tracks (t j : Nat) := wires ruler (2*j) t

theorem samples (t j : Nat) :
    observe (frame seed t) j=trace (tracks t j) := by
  funext n
  dsimp only [observe,trace,tracks,wires,bitAt,row,atStep]
  rw [← add]
  change  _ = _
  simp only [address,other,period,Nat.mul_succ]
  rfl

theorem inspect_frame (t j : Nat) :
    inspect (frame seed t) j=command (tracks t j) := by rw [inspect,samples];rfl

theorem view_shift (t j m : Nat) :
    tracks (t+period j*m) j=(tracks t j).later m := (later ruler _ t m).symm

theorem same_config (t j m : Nat) :
    (inspect (frame seed (t+period j*m)) j).setting =
      (inspect (frame seed t) j).setting := by
  rw [inspect_frame,inspect_frame,view_shift,command_later]
  rfl

theorem same_command (t j m : Nat) :
    inspect (frame seed (t+period j*(4*m))) j=inspect (frame seed t) j := by
  rw [inspect_frame,inspect_frame,view_shift,command_later]
  let q := tracks t j
  have restore (n : Nat) : q.a (4*n)=q.a 0 ∧ q.b (4*n)=q.b 0 := by
    induction n with
    | zero => exact ⟨rfl,rfl⟩
    | succ n ih =>
      rw [Nat.mul_succ,q.b2.double,
          show 4*n+4=4*n+(1+1)+(1+1) by omega,q.a1.double,q.a1.double]
      exact ih
  obtain ⟨a,b⟩ := restore m
  unfold q at a b
  rw [a,b]
  rfl

/-- Use absolute times only in the proof, to relate different finite
initial patches. The actual reading algorithm only needs the row. -/
def absolute (k j : Nat) := 384*k+arrival (phase k) j

theorem current (k j : Nat) :
    state (phase k) j=frame seed (absolute k j) := by
  rw [state,phase,absolute,add];rfl

theorem absolute_step (k j : Nat) :
    absolute k (j+1)=absolute k j+duration (frame seed (absolute k j)) j := by
  rw [← current,absolute,arrival,← Nat.add_assoc];rfl

theorem aligned (k j m : Nat) :
    absolute (k+4^j*m) j=absolute k j+period j*m := by
  induction j generalizing m with
  | zero => simp [absolute,arrival,freq,Nat.mul_add]
  | succ j ih =>
    rw [absolute_step,absolute_step,Nat.pow_succ,Nat.mul_assoc (4^j),ih,
      duration,duration,same_command,doubling,Nat.mul_assoc (period j) 4]
    omega

theorem progresses (k j : Nat) :
    arrival (phase k) j < arrival (phase k) (j+1) ∧
    21≤(issue (phase k) j).cost ∧ (issue (phase k) j).cost≤25 := by
  have b : 21≤(issue (phase k) j).cost ∧ (issue (phase k) j).cost≤25 := by
    rw [issue,current,inspect_frame]
    exact bounds _
  refine ⟨?_,b⟩
  rw [arrival]
  exact Nat.lt_add_of_pos_right (Nat.mul_pos (Tapped.pos ruler _) (Nat.lt_of_lt_of_le
    (by decide : 0<21) b.1))

theorem first_control (x : Row) (j : Nat) :
    (inspect x j).active=(x (address j)) ∧
    (inspect x j).delayed=(x (other j) ^^ (inspect x j).setting.base) := by
  unfold inspect
  rw [decision]
  dsimp only
  have a : observe x j 0=(x (address j),x (other j),x (address (j+1))) := by
    simp [observe,origin]
  rw [a]
  exact ⟨rfl,rfl⟩

theorem performed (k j : Nat) :
    let x := phase k
    let s := state x j
    let u := issue x j
    let w := ready x j
    let y := state x (j+1)
    w (address j)=s (address j) ∧
    w (other j)=u.setting.base ∧
    y (other j)=(w (other j) ^^ u.active) ∧
    y (address (j+1))=(w (address (j+1)) ^^ !u.active) := by
  let t := absolute k j
  let q := tracks t j
  obtain ⟨a,b⟩ := selected q
  obtain ⟨c,d⟩ := writes q
  dsimp only
  rw [state_step,ready,issue,current,duration,inspect_frame,← add,← add]
  have zero : q.a 0=frame seed t (address j) := by
    change frame seed (t+period j*0) _=_
    rw [Nat.mul_zero,Nat.add_zero]
    rfl
  rw [show address (j+1)=ruler.fromSite (2*j+2) by rw [address,Nat.mul_succ]]
  exact ⟨a.trans zero,b,c,d⟩

/-- The incoming bit and the condition on the previous write both
enter the new decision. The two addresses coincide literally. -/
theorem feedback (k j : Nat) :
    let x := phase k
    let a := issue x j
    let b := issue x (j+1)
    b.active=((ready x j (address (j+1)) ^^ !a.active)) := by
  let x := phase k
  exact (first_control (state x (j+1)) (j+1)).1.trans
    (performed k j).2.2.2

end Rule30.Ruler.Tapped.Flow
