import Rule30.TransitInstructionShear

/-!
At each carry address choose a future clock beat and either a raw
storage bit or an instruction flag. The constructive phase encoder
realizes any finite script, with the entire lower region unchanged
and the script recurring forever.
-/
namespace Rule30.Transit.Instruction
open Ruler Arithmetic
open Front (Rays)

def beat (x : Row) (k : Nat) : Row := frame x (5*k)

theorem beat.add (x : Row) (k u : Nat) : beat (beat x k) u = beat x (k+u) := by
  rw [beat,beat,beat,Nat.mul_add,Ruler.add]

inductive Signal
  | data (delay : Nat)
  | gate (delay : Nat)

def Signal.sense (x : Row) : Signal → Row
  | .data d => beat x d
  | .gate d => flags (beat x d)

theorem Signal.change {x y : Row} {j : Int} (s : Signal) (h : Rightmost x y j) :
    Rightmost (s.sense x) (s.sense y) j := by
  cases s with
  | data d => exact Ruler.front h (5*d)
  | gate d => exact flags.change (Ruler.front h (5*d))

theorem Signal.gate_eq (x : Row) (j : Int) (k d : Nat) :
    (gate d).sense (beat x k) j = (current x (j-2) (k+d)).shear := by
  rw [sense,beat.add]
  rfl

theorem Signal.data_eq (x : Row) (j : Int) (k d : Nat) :
    (data d).sense (beat x k) j = frame x (5*(k+d)) j := by
  rw [sense,beat.add]
  rfl

def packet (x : Row) (r : Nat → Int) (i : Nat) (s : Nat → Signal) : Tape :=
  fun u => (s u).sense x (r (i+u))

/-- Choose the phase by resolving one previously free bit at a time. -/
def encode (x : Row) (p : Nat) (r : Nat → Int) (i k : Nat) (s : Nat → Signal)
    (w : Tape) : Nat → Nat
  | 0 => 0
  | n+1 =>
    let m := encode x p r i k s w n
    if packet (beat x (k+p*2^i*m)) r i s n = w n then m else m+2^n

variable {x : Row} {p : Nat} {r : Nat → Int} {j : Int}

theorem change (h : Rays x p r) (i k : Nat) :
    Rightmost (beat x (k+p*2^i)) (beat x k) (r i) := by
  rw [beat,beat]
  constructor
  · rw [show 5*(k+p*2^i)=5*k+p*2^i+p*2^i+p*2^i+p*2^i+p*2^i by omega,
      h.flip,h.flip,h.flip,h.flip,h.flip]
    simp
  intro j lt
  rw [show 5*(k+p*2^i)=5*k+p*2^i*5 by omega]
  exact h.right i _ _ lt

theorem stay (h : Rays x p r) (i k d : Nat) (right : r i<j) (s : Signal) :
    s.sense (beat x (k+p*2^i*d)) j=s.sense (beat x k) j := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.mul_succ,← Nat.add_assoc,(s.change (change h i _)).2 _ right,ih]

theorem repeat_packet (h : Rays x p r) (i k n d : Nat) (s : Nat → Signal) :
    Agree n (packet (beat x (k+p*2^(i+n)*d)) r i s) (packet (beat x k) r i s) :=
  fun u lt => stay h _ _ _ (h.earlier (by omega)) (s u)

theorem encoded (h : Rays x p r) (i k n : Nat) (s : Nat → Signal) (w : Tape) :
    let m := encode x p r i k s w n
    m<2^n ∧ Agree n (packet (beat x (k+p*2^i*m)) r i s) w := by
  induction n with
  | zero => exact ⟨by simp [encode],fun _ hi => by omega⟩
  | succ n ih =>
    dsimp only at ih ⊢
    let m := encode x p r i k s w n
    rw [encode,Nat.pow_succ]
    split
    next e =>
      refine ⟨by omega,fun u lt => ?_⟩
      by_cases eq : u=n
      · subst u;exact e
      exact ih.2 u (by omega)
    next e =>
      refine ⟨by omega,fun u lt => ?_⟩
      rw [Nat.mul_add,← Nat.add_assoc,Nat.mul_assoc p (2^i) (2^n),← Nat.pow_add]
      have c := (s u).change (change h (i+n) (k+p*2^i*m))
      by_cases eq : u=n
      · subst u
        exact (show ∀ a b c : Bool, a≠b → b≠c → a=c by decide) _ _ _ c.1 e
      exact (c.2 _ (h.earlier (by omega))).trans (ih.2 u (by omega))

/-- All prescribed bits repeat after the same period, with no
change anywhere to the right of the first programmed address. -/
theorem script (h : Rays x p r) (i k n : Nat) (s : Nat → Signal) (w : Tape) :
    let m := encode x p r i k s w n
    m<2^n ∧ ∀ d,
      let y := beat x (k+p*2^i*m+p*2^(i+n)*d)
      (∀ j>r i, y j = beat x k j) ∧ Agree n (packet y r i s) w := by
  let m := encode x p r i k s w n
  have q := encoded h i k n s w
  refine ⟨q.1,fun d => ⟨fun j lt => ?_,fun u l => ?_⟩⟩
  · rw [Nat.pow_add,← Nat.mul_assoc p (2^i) (2^n),Nat.mul_assoc (p*2^i) (2^n) d, Nat.add_assoc]
    rw [← Nat.mul_add]
    simpa only [Signal.data_eq,Nat.add_zero,m] using stay h i k (m+2^n*d) lt (.data 0)
  exact (repeat_packet h i (k+p*2^i*m) n d s u l).trans (q.2 u l)

end Rule30.Transit.Instruction
