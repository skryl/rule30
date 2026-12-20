import Rule30.BobbinRelayRailTwin

/-!
A certificate for long records. Completed pulses are discharged
symbolically as soon as they appear, keeping the checked profile
short while preserving the exact count and the entire marker.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin
open RingScan Carry Shadow.Control Counter
set_option Elab.async false
set_option maxHeartbeats 3000000

def train (u a : Trace) : Nat → Trace
  | 0 => a
  | i+1 => u ++ train u a i

theorem regular (i : Nat) : train pulse Short.mark i=Short.line i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [train,Short.line,ih]

structure Link where
  span : Nat
  next : Trace
  gain : Nat
  trailer : Trace

def Link.valid (t : Link) (w : Nat) (u a : Trace) :=
  let z := train t.next t.trailer t.gain
  walk u w.testBit t.span == t.next &&
    decide (∀ j : Fin t.span,fillTrace u w.testBit j.val=w.testBit j.val) &&
    checkFor lastFive t.span w z (z.length-a.length) a

variable {x : Tape} {n i j w : Nat} {u a v b r c : Trace}

theorem Link.apply (t : Link) (e : t.valid w u a=true)
    (h : At x n (train u a i)) (p : Window x n t.span w.testBit) :
    At x (n+t.span) (train t.next t.trailer (i+t.gain)) := by
  simp only [valid,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at e
  induction i generalizing x with
  | zero =>
    rw [Nat.zero_add]
    exact soundFor lastFive_ok h p e.2
  | succ i ih =>
    obtain ⟨f,g⟩ := At.take (a:=u) (b:=train u a i) h
    have z := (p.sweep f).trans e.1.1
    have eq : t.next.length=u.length := (congrArg List.length z).symm.trans (size _ _ _)
    have d := ih g (p.cycle f e.1.2)
    rw [Nat.succ_add,train]
    exact At.extend (by unfold At;rw [eq];exact z) (by rw [eq];exact d)

abbrev Route := List Link

def length : Route → Nat
  | [] => 0
  | t::s => t.span+length s

def raise : Route → Nat
  | [] => 0
  | t::s => t.gain+raise s

def accepts (v b : Trace) : Route → Nat → Trace → Trace → Bool
  | [],_,u,a => u == v && a == b
  | t::s,w,u,a => t.valid w u a && accepts v b s (w >>> t.span) t.next t.trailer

variable {s z : Route}

theorem compose (e : accepts v b s w u a=true)
    (f : accepts r c z (w >>> length s) v b=true) :
    accepts r c (s++z) w u a=true := by
  induction s generalizing w u a with
  | nil =>
    simp only [accepts,Bool.and_eq_true,beq_iff_eq] at e
    rw [e.1,e.2]
    exact f
  | cons t s ih =>
    rw [accepts,Bool.and_eq_true] at e
    rw [length,Nat.shiftRight_add] at f
    rw [List.cons_append,accepts,Bool.and_eq_true]
    exact ⟨e.1,ih e.2 f⟩

theorem verified (e : accepts v b s w u a=true)
    (h : At x n (train u a i)) (p : Window x n (length s) w.testBit) :
    At x (n+length s) (train v b (i+raise s)) := by
  induction s generalizing u a n i w with
  | nil =>
    simp only [accepts,Bool.and_eq_true,beq_iff_eq] at e
    rw [←e.1,←e.2]
    exact h
  | cons t s ih =>
    rw [accepts,Bool.and_eq_true] at e
    rw [length] at p
    rw [length,raise,←Nat.add_assoc,←Nat.add_assoc]
    apply ih e.2 (t.apply e.1 h (fun k l => p k (by omega)))
    intro k l
    rw [Nat.add_assoc,p _ (by omega),Nat.testBit_shiftRight]

theorem verified_rear (e : accepts pulse Short.mark s w pulse Short.mark=true)
    (h : At x n (Short.line i)) (p : Window x n (length s) w.testBit) :
    At x (n+length s) (Short.line (i+raise s)) := by
  rw [←regular] at h ⊢
  exact verified e h p

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin
