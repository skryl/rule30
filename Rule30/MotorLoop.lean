import Rule30.MotorLoopReturn

/-! On a successful return, the complete infinite row has exactly the same
format, translated two sites to the right, with a new injective payload.
The run is autonomous for the whole duration, including the intermediate
ticks. The loop guard does not itself serve as the alarm. -/
namespace Rule30.Quick.Seven.Library.Steer.Motor.Loop
open Watched (Top)
open Rotor.Front.Pair.Compass.Port.Wake.Archive (restore restore_eq top_run)

def state (x k : Nat) := iterateSource payload x k
def runs (x k : Nat) := ∀ i<k, enabled (state x i)=true
def start (j : Int) (x : Nat) := seed j (load x)

variable {x y n k : Nat} {j : Int}

theorem load_high (x i : Nat) : (load x).testBit (62+i)=x.testBit i := by
  have e : load x >>> 62=x := by
    rw [Nat.shiftRight_eq_div_pow,load]
    unfold frame fixed
    omega
  exact (Nat.testBit_shiftRight ..).symm.trans (congrArg (·.testBit i) e)

theorem literal (j : Int) (x i : Nat) :
    start j x (j+92+↑i)=x.testBit i := by
  rw [start,show j+92+↑i=j+30+↑(62+i:Nat) by omega,(prepared _ _).data,load_high]

theorem phase (j : Int) (x : Nat) :
    run (start j x) 11=seed (j+1) (middle x) :=
  ((prepared j _).next (starts x)).whole

theorem code_cell (j : Int) (x : Nat) {i : Nat} (hi : i<8) :
    run (start j x) 11 (j+85+↑i)=(symbol (middle x)).testBit i := by
  rw [phase,show j+85+↑i=j+1+30+↑(54+i:Nat) by omega,(prepared _ _).data,symbol,
      ←Nat.shiftRight_eq_div_pow,show (256:Nat)=2^8 by decide,
      Nat.testBit_mod_two_pow,decide_eq_true hi,Bool.true_and,Nat.testBit_shiftRight]

theorem two (j : Int) (x : Nat) :
    run (start j x) 22=seed (j+2) (advance (middle x)) := by
  rw [show (22:Nat)=11+11 by rfl,run_add,phase,show j+2=j+1+1 by omega]
  exact ((prepared _ _).next (continues x)).whole

theorem cycle_iff (j : Int) (x : Nat) :
    (∃ y, run (start j x) 22=start (j+2) y) ↔ enabled x=true := by
  rw [two]
  constructor
  · rintro ⟨y,e⟩
    have equal : advance (middle x)=load y := by
      apply Nat.eq_of_testBit_eq
      intro i
      rw [←(prepared (j+2) _).data i,e,start,(prepared _ _).data]
    cases h : enabled x with
    | false => exact False.elim (no_frame h y equal)
    | true => rfl
  · intro h
    exact ⟨payload x, by rw [(reload x).mpr h];rfl⟩

theorem cycle (j : Int) (h : enabled x=true) :
    run (start j x) 22=start (j+2) (payload x) := by
  rw [two,(reload x).mpr h];rfl

theorem schedule (h : runs x k) :
    word (load x) (2*k)=load (state x k) ∧ live (load x) (2*k) := by
  induction k generalizing x with
  | zero =>
    constructor
    · rfl
    intro i hi; omega
  | succ k ih =>
    have first : enabled x=true := h 0 (by omega)
    have more : runs (payload x) k := fun i hi => h (i+1) (by omega)
    obtain ⟨e,l⟩ := ih more
    constructor
    · rw [show 2*(k+1)=2*k+1+1 by omega]
      change word (advance (middle x)) (2*k)=load (state (payload x) k)
      rw [(reload x).mpr first,e]
    intro i hi
    match i with
    | 0 =>
      change trigger (load x) = true → False
      rw [starts];decide
    | 1 =>
      change trigger (middle x) = true → False
      rw [continues];decide
    | i+2 =>
      change ¬done (word (advance (middle x)) i)
      rw [(reload x).mpr first]
      exact l i (by omega)

theorem orbit (far : 19≤j) (h : runs x k) :
    run (start j x) (22*k)=start (j+2*↑k) (state x k) ∧
      ∀ t<22*k, ¬reports (run (start j x) t) := by
  obtain ⟨e,l⟩ := schedule h
  obtain ⟨r,q⟩ := (prepared j _).passes far l
  rw [e,show j+↑(2*k)=j+2*↑k by omega,show 11*(2*k)=22*k by omega] at r
  rw [show 11*(2*k)=22*k by omega] at q
  exact ⟨r.whole,q⟩

private theorem evolve_eq (a t : Nat) :
    Packet.evolve a t=Rotor.Front.evolve a t := by
  induction t generalizing a with
  | zero => rfl
  | succ t ih => rw [Packet.evolve,ih,Rotor.Front.evolve];rfl

/-- External recovery from the payload alone. No history log or frame required. -/
def previous (y : Nat) := restore 22 y / 2^20

theorem previous_payload (x : Nat) : previous (payload x)=x := by
  rw [previous,tail_rule,evolve_eq,restore_eq]
  unfold frame fixed
  omega

def reverseSteps : Nat → Nat → Nat
  | 0,x => x
  | k+1,x => previous (reverseSteps k x)

theorem recovered (x k : Nat) : reverseSteps k (state x k)=x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [reverseSteps,show state x (k+1)=state (payload x) k by rfl,ih,previous_payload]

theorem injective (k : Nat) (e : state x k=state y k) : x=y := by
  rw [←recovered x k,e,recovered]

theorem grows (h : Top x n) : Top (payload x) (n+20) := by
  rw [tail_rule,evolve_eq]
  apply top_run
  have e : (frame 224/2^42+2^20*x) >>> 20=x := by
    rw [Nat.shiftRight_eq_div_pow]
    unfold frame fixed
    omega
  have b (i : Nat) : (frame 224/2^42+2^20*x).testBit (20+i)=x.testBit i :=
    (Nat.testBit_shiftRight ..).symm.trans (congrArg (·.testBit i) e)
  constructor
  · rw [Nat.add_comm n 20,b,h.1]
  intro i hi
  rw [show i=20+(i-20) by omega,b,h.2 _ (by omega)]

theorem size (h : Top x n) (k : Nat) : Top (state x k) (n+20*k) := by
  induction k generalizing n x with
  | zero => exact h
  | succ k ih =>
    rw [show n+20*(k+1)=n+20+20*k by omega]
    exact ih (grows h)

theorem contents (far : 19≤j) (h : runs x k) (i : Nat) :
    run (start j x) (22*k) (j+2*↑k+92+↑i)=(state x k).testBit i := by
  rw [(orbit far h).1,literal]

end Rule30.Quick.Seven.Library.Steer.Motor.Loop
