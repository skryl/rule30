import Rule30.BobbinLogicTailPrimeEpochSwitchFixed

/-!
The fixed-ray decision works forever with an arbitrary independent
suffix starting at the target itself. Retention at every tick keeps
all suffix distinctions. The arithmetic interpretation is asserted
for the compiled high inputs, not for every replacement suffix.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
namespace Field.Pair.Prime.Epoch.Half.Memory.Switch.Register.Fixed
open Arithmetic (Agree)
open Transit

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

variable {s w w' : Tape} {R : Nat → Nat} {d i m a x y : Nat}
variable {p : Chain.Signs} {u : Nat → Bool}

def target (R : Nat → Nat) (i m : Nat) := R (i+(m+1+2))

theorem fixed_prefix (h : Tower s d R) (q : Same (target R i m) w w')
    (wait t : Nat) :
    Agree (m+1) (trace w R i wait t) (trace w' R i wait t) := by
  intro j l
  have f := (retained false w w' (moment i wait t) _).mpr q
  have g : R (i+(j+2))<target R i m :=
    Nat.lt_of_lt_of_le (h.grows (i+(j+2))) (h.order (by omega))
  rw [direct,direct]
  exact f _ g

theorem fixed_change (q : Same (target R i m) w w') (wait t : Nat) :
    (trace w R i wait t (m+1) ^^ trace w R i wait (t+1) (m+1))=
    (trace w' R i wait t (m+1) ^^ trace w' R i wait (t+1) (m+1)) := by
  rw [direct,direct]
  exact toggle_same q (moment i wait t) (moment i wait (t+1))

def Pulse (trace : Split.Signals) (m a : Nat)
    (aux : Tape) (u v change : Bool) :=
  ∀j,let t := 2^(m+1)*j
     let k := t+2^m
     Agree (m+1) (trace t) (Lag.branch aux a m u (!v)) ∧
     Agree (m+1) (trace k) (Lag.branch aux a m u v) ∧
     (trace k (m+1) ^^ trace (k+1) (m+1))=change

private theorem carries (h : Tower s d R) (q : Same (target R i m) w w')
    (wait : Nat) {aux : Tape} {f : Split.Signals} {r v b : Bool}
    (e : West.Receives f (trace w' R i wait) m a x y aux r v b) :
    Pulse (trace w R i wait) m a aux r v b := by
  intro j
  obtain ⟨_,c,e',_,_,change,_⟩ := e j
  refine ⟨fun t l => (fixed_prefix h q wait _ t l).trans (c t l),
    fun t l => (fixed_prefix h q wait _ t l).trans (e' t l),?_⟩
  exact (fixed_change q wait _).trans change

def Unrestricted (R : Nat → Nat) (i : Nat) (p : Chain.Signs) (m : Nat) :=
  let s := West.seed
  let f := physical s R i p
  ∀a,a<m → ∃aux l r z,∀u v,∃x<2^(m+1),∀c : Pair,
    let w := Split.compile s R i p c (m+1) x 1
    let wait := delayToCarry s R i p c
    let stop := target R i m
    let change := z ^^ ((u ^^ l) && (v ^^ r))
    (∀y,0<y →
      let wy := Split.compile s R i p c (m+1) x y
      Same stop wy w ∧ West.Receives f (trace wy R i wait) m a x y aux u v change) ∧
    (∀tail,
      let wire := cut w stop tail
      (∀j,wire (stop+j)=tail j) ∧ Pulse (trace wire R i wait) m a aux u v change)

theorem unrestricted (h : Tower West.seed d R) (b : Device West.seed R i u p)
    (m : Nat) : Unrestricted R i p m := by
  intro a lt
  let s := West.seed
  let f := physical s R i p
  obtain ⟨aux,l,r,z,selects⟩ := West.passes h i p m a lt
  refine ⟨aux,l,r,z,fun u v => ?_⟩
  obtain ⟨x,hx,g⟩ := selects u v
  refine ⟨x,hx,fun c => ?_⟩
  let wait := delayToCarry s R i p c
  have each (y : Nat) (hy : 0<y) :
      West.Receives f (trace (Split.compile s R i p c (m+1) x y) R i wait)
        m a x y aux u v (z ^^ ((u ^^ l) && (v ^^ r))) := by
    have e : trace (Split.compile s R i p c (m+1) x y) R i wait =
        West.taps R i p (Split.setting f (m+1) x y) :=
      (physical_trace h b c hx hy).trans (funext (West.sampled R i p _)).symm
    rw [e]
    exact g y hy
  refine ⟨fun y hy => ⟨lower h i p c hx hy,each y hy⟩,fun tail => ?_⟩
  exact ⟨cut_tail _ _ _,carries h (cut_prefix _ _ _) _ (each 1 (by decide))⟩

/-- The entire suffix remains distinguishable throughout execution,
    even at ticks between observations. -/
theorem retained_suffix (w r v : Tape) (stop t len : Nat) :
    Same (stop+len) (data false (cut w stop r) t) (data false (cut w stop v) t) ↔
      Same len r v := by
  rw [retained]
  constructor
  · intro e j l
    have q := e (stop+j) (by omega)
    rwa [cut_tail,cut_tail] at q
  intro e j l
  by_cases q : j<stop
  · rw [cut,cut,if_pos q,if_pos q]
  rw [cut,cut,if_neg q,if_neg q]
  exact e _ (by omega)

theorem fixed :
    ∃d R g,Tower West.seed d R ∧ Connected West.seed R g ∧
      ∀i m,Split.Independent West.seed d R i (g i) (m+1) ∧ Unrestricted R i (g i) m := by
  obtain ⟨d,R,g,h,c,e⟩ := Split.coupled
  exact ⟨d,R,g,h,c,fun i m => ⟨(e i _).1,unrestricted h (c i).1 _⟩⟩

end Field.Pair.Prime.Epoch.Half.Memory.Switch.Register.Fixed
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
