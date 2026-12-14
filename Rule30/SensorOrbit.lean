import Rule30.SensorCycle

/-!
Stationary repeated sampling with a fixed controller. Every new
sample is a function of the current right-hand word. In latching
mode one positive sample forces all later samples to be positive.
-/
namespace Rule30.Sensor
open Motion ReturnMemory Reflect Center Center.Reverse Center.Cycle Center.Masks

def epoch (x : Row) (n : Nat) := run x (373*n)
def reading (x : Row) (n : Nat) := event (epoch x n) 0

theorem epoch_next (x : Row) (n : Nat) : epoch x (n+1)=run (epoch x n) 373 := by
  rw [epoch,Nat.mul_succ,run_add]
  rfl

variable {x : Row} {a b : Bool} {n m : Nat}

theorem Ready.revisit (p : Ready x a b) (n : Nat) :
    ∃ c, Ready (epoch x n) a c := by
  induction n with
  | zero => exact ⟨b,p⟩
  | succ n ih =>
    obtain ⟨c,q⟩ := ih
    rw [epoch_next]
    exact ⟨_,q.next⟩

theorem Ready.loop (p : Ready x a b) (n : Nat) :
    run x (373*n+6) 1=reading x n ∧
    run x (373*n+46) (-28)=a ∧
    run x (373*n+46) (-24)=reading x n ∧
    (∀ i : Nat, i<32 → run x (373*n+(55+10*i)) (-31+↑i)=(a && reading x n)) ∧
    Ready (epoch x (n+1)) a (a && reading x n) := by
  obtain ⟨c,h⟩ := p.revisit n
  rw [run_add _ _ 6,run_add _ _ 46,epoch_next]
  refine ⟨h.read,h.trigger.1,h.trigger.2,?_,h.next⟩
  intro i hi
  rw [run_add,show 55+10*i=53+(10*i+2) by omega]
  exact h.flight i hi

theorem Ready.paths (p : Ready x a b) (n : Nat) :
    let z := run x (373*n+36)
    (In z (-19) true ↔ reading x n=true) ∧
    (Out z (-11) false ↔ reading x n=false) ∧
    (reading x n=false → Out (run z 10) (-10) false) ∧
    Live (run z 10) (-25) (reading x n) (move a (wire a)) := by
  obtain ⟨c,h⟩ := p.revisit n
  have s := h.branch
  dsimp only
  rw [run_add]
  have e := s.path.1
  have f := s.out_iff
  have q := s.resume
  rw [show ∀ b : Bool, ((!b)=false ↔ b=true) by decide] at e
  rw [show ∀ b : Bool, ((!b)=true ↔ b=false) by decide] at f
  rw [Bool.not_not] at q
  refine ⟨e,f,?_,q⟩
  intro u
  unfold reading at u
  rw [u] at s
  exact s.positive.2.2

theorem Ready.latched (p : Ready x true b) (hit : reading x n=true) (later : n≤m) :
    reading x m=true := by
  induction later with
  | refl => exact hit
  | @step m _ ih =>
    have q := (p.loop m).2.2.2.2
    rw [ih] at q
    exact q.on

theorem Ready.hit_iff (p : Ready x true b) (m : Nat) :
    run x (373*m+46) (-24)=true ↔ ∃ n≤m, reading x n=true := by
  rw [(p.loop m).2.2.1]
  exact ⟨fun h => ⟨m,Nat.le_refl _,h⟩,fun ⟨_,le,h⟩ => p.latched h le⟩

def seed (a : Bool) (w : List Bool) : Row := fun i =>
  if i≤0 then wire a (-i).toNat
  else if i≤4 then (5:Nat).testBit (i-1).toNat else w[(i-5).toNat]?.getD false

theorem prepared (a : Bool) (w : List Bool) : Ready (seed a w) a false := by
  constructor
  · intro i
    rw [seed,if_pos (by omega)]
    congr 1
    omega
  have h : word (seed a w) (0+1) 13%16=5 := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [show 16=2^4 by rfl,Nat.testBit_mod_two_pow]
    by_cases lt : i<4
    · rw [decide_eq_true lt,Bool.true_and,word_bit _ _ (by omega),seed,if_neg (by omega),
        if_pos (by omega),show ((0:Int)+1+i-1).toNat=i by omega]
    rw [decide_eq_false lt,Bool.false_and,Nat.testBit_lt_two_pow
      (Nat.lt_of_lt_of_le (show 5<2^4 by decide) (Nat.pow_le_pow_right (by decide) (by omega)))]
  rw [Out,Member,outgoing,if_neg (by decide),repeat_bit,h,
    decide_eq_true (show word (seed a w) (0+1) 13<16*2^9 from short _ _ 13),Bool.true_and]
  decide

theorem input (a : Bool) (w : List Bool) (i : Nat) :
    seed a w (5+↑i)=w[i]?.getD false := by
  rw [seed,if_neg (by omega),if_neg (by omega),show ((5:Int)+↑i-5).toNat=i by omega]

theorem first (a : Bool) (w : List Bool) :
    let z := seed a w
    reading z 0=(z 5 || ((!z 6) && (!z 7))) := by
  have eq : ∀ r s t : Bool,
      test (5+16*r.toNat+32*s.toNat+64*t.toNat)=(r || ((!s) && (!t))) := by decide +kernel
  let z := seed a w
  have e : word z (0+1) 7=5+16*(z 5).toNat+32*(z 6).toNat+64*(z 7).toNat := by
    have aux : ∀ r s t : Bool, (1:Nat)+2*(0+2*(1+2*(0+2*(r.toNat+2*(s.toNat+2*t.toNat)))))=
        5+16*r.toNat+32*s.toNat+64*t.toNat := by decide +kernel
    exact aux _ _ _
  change test (word z (0+1) 7) = _
  rw [e,eq]

end Rule30.Sensor
