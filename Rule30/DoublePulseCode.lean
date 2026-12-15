import Rule30.DoubleGuard

/-!
The station at site zero writes an entire tag as a short time word.
A nonzero 64-tick slot has eight initial zeros, 45 high ticks, ten
steering bits and a final high. The controller has an additional
16 zero ticks at its start. Increasing offsets point into the past.
-/
namespace Rule30.Double.Pulse
open Guard

/-- Chronological order is high bit to low bit, ending with the current
sample. The low nine bits distinguish the three nonzero tags. -/
def ending (t : Fin 4) : Nat :=
  if t.val=1 then 0b11010110001 else if t.val=2 then 0b00001101001
  else if t.val=3 then 0b01011101001 else 0

def slot (t : Fin 4) (k : Nat) : Bool :=
  if k<11 then (ending t).testBit k else decide (t.val≠0 ∧ k<56)

def sample (n : Nat) (tag : Nat → Fin 4) (d : Nat) : Bool :=
  if d/64≤n then slot (tag (d/64)) (d%64) else false

/-- Install one bit at every diagonal, the latest bit last. -/
def write (x : Nat) (b : Nat → Bool) : Nat → Nat → Nat
  | _, 0 => x
  | d, k+1 => 2*H (write x b (d+1) k)+(b d).toNat

def program (x n : Nat) (tag : Nat → Fin 4) :=
  write x (sample n tag) 0 (80+64*n)

theorem write_span (x d k : Nat) (b : Nat → Bool) :
    Span x (write x b d k) k := by
  induction k generalizing d with
  | zero => simp [Span,write,power]
  | succ k ih =>
    rw [write]
    exact (ih (d+1)).add (Span.insert _ _ (by cases b d <;> decide))

theorem program_top (x n : Nat) (tag : Nat → Fin 4) :
    program x n tag >>> (80+64*n) = power (80+64*n) x :=
  Eq.symm (write_span _ _ _ _)

def path (x g : Nat) (b : Nat → Bool) (d : Nat) := write x b d (g-d)

theorem path_step {x g d : Nat} {b : Nat → Bool} (lt : d<g) :
    path x g b d = 2*H (path x g b (d+1)) + (b d).toNat := by
  rw [path,show g-d=g-(d+1)+1 by omega,write]
  rfl

theorem path_bit {x g d : Nat} {b : Nat → Bool} (lt : d<g) :
    (path x g b d).testBit 0=b d := by
  rw [path_step lt,Nat.testBit_zero]
  cases b d <;> simp <;> omega

theorem path_span (x g : Nat) (b : Nat → Bool) {d : Nat} (le : d≤g) :
    Span (path x g b d) (write x b 0 g) d := by
  induction d with
  | zero => simp [Span,path,power]
  | succ d ih =>
    have e : Span (path x g b (d+1)) (path x g b d) 1 := by
      rw [path_step (show d<g by omega)]
      exact Span.insert _ _ (by cases b d <;> decide)
    have p := e.add (ih (by omega))
    rw [show 1+d=d+1 by omega] at p
    exact p

theorem read_path (x n : Nat) (tag : Nat → Fin 4) {d q : Nat}
    (lt : d<80+64*n) (h : power d q = program x n tag >>> d) :
    q = path x (80+64*n) (sample n tag) d :=
  power_inj (h.trans (Eq.symm (path_span _ _ _ (Nat.le_of_lt lt))))

theorem program_bit (x n : Nat) (tag : Nat → Fin 4) {d q : Nat}
    (lt : d<80+64*n) (h : power d q = program x n tag >>> d) :
    q.testBit 0=sample n tag d := by
  rw [read_path x n tag lt h,path_bit lt]

/-- Nine samples at one site. Argument zero is the latest reading. -/
def agrees (a : Nat → Bool) (v : Nat) : Bool :=
  decide (∀ k : Fin 9, a k.val=v.testBit k.val)

def decode (a : Nat → Bool) : Nat :=
  if agrees a 0b010110001 then 1 else if agrees a 0b001101001 then 2
  else if agrees a 0b011101001 then 3 else 0

theorem decode_eq {a b : Nat → Bool} (e : ∀ i<9, a i=b i) : decode a=decode b := by
  have same (v : Nat) : agrees a v=agrees b v := by
    unfold agrees
    simp only [e _ (Fin.isLt _)]
  simp only [decode,same]

theorem decode_dark {a : Nat → Bool} (e : a 0=false) : decode a=0 := by
  have k (v : Nat) (l : v.testBit 0=true) : agrees a v=false := by
    rw [agrees,decide_eq_false_iff_not]
    intro h
    exact Bool.noConfusion (e.symm.trans ((h 0).trans l))
  simp [decode,k _ (by decide : (0b010110001:Nat).testBit 0=true),
    k _ (by decide : (0b001101001:Nat).testBit 0=true),
    k _ (by decide : (0b011101001:Nat).testBit 0=true)]

theorem slot_dark (t : Fin 4) {i : Nat} (h : 56≤i) : slot t i=false := by
  simp [slot,show ¬i<11 by omega,show ¬i<56 by omega]

theorem slot_empty {t : Fin 4} (e : t.val=0) (i : Nat) : slot t i=false := by
  simp [slot,ending,e]

set_option maxHeartbeats 1000000 in
private theorem slot_decode : ∀ t : Fin 4, ∀ i : Fin 56,
    decode (fun k => slot t (i.val+k)) = if i.val=0 then t.val else 0 := by
  decide +kernel

theorem decode_sample (n : Nat) (tag : Nat → Fin 4) {d : Nat} :
    decode (fun i => sample n tag (d+i)) = scheduled n tag d := by
  by_cases h : d/64≤n
  · by_cases small : d%64<56
    · have same (i : Nat) (l : i<9) :
          sample n tag (d+i)=slot (tag (d/64)) (d%64+i) := by
        rw [sample,show (d+i)/64=d/64 by omega,if_pos h,
          show (d+i)%64=d%64+i by omega]
      rw [decode_eq same]
      simpa only [scheduled,h,and_true] using slot_decode (tag (d/64)) ⟨d%64,small⟩
    have dark : sample n tag (d+0)=false := by
      rw [Nat.add_zero,sample,if_pos h,slot_dark _ (by omega)]
    rw [decode_dark dark,scheduled,if_neg (by omega)]
  have dark : sample n tag (d+0)=false := by rw [Nat.add_zero,sample,if_neg h]
  rw [decode_dark dark,scheduled,if_neg (by omega)]

/-- A read crossing the early edge starts with a low sample. No
assumption on the earlier controller samples is necessary. -/
theorem decode_middle (n : Nat) (tag : Nat → Fin 4) {d : Nat} {a : Nat → Bool}
    (lt : d<80+64*n) (h : ∀ i, d+i<80+64*n → a i=sample n tag (d+i)) :
    decode a=scheduled n tag d := by
  rw [← decode_sample]
  by_cases l : d+8<80+64*n
  · exact decode_eq (fun i hi => h i (by omega))
  have e : sample n tag (d+0)=false := by
    rw [sample,if_neg (by omega)]
  rw [decode_dark ((h 0 (by omega)).trans e),decode_dark e]

theorem sample_at {n j i : Nat} (tag : Nat → Fin 4) (le : j≤n) (small : i<64) :
    sample n tag (64*j+i)=slot (tag j) i := by
  rw [sample,show (64*j+i)/64=j by omega,if_pos le,show (64*j+i)%64=i by omega]

end Rule30.Double.Pulse
