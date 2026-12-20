import Rule30.BobbinRelayRailTwinTravel

/-! Join finite forward checks with no bound on the existing train. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

namespace Forward

abbrev Track := List Path

def length : Track → Nat
  | [] => 0
  | t::s => t.span+length s

def gain : Track → Nat
  | [] => 0
  | t::s => t.extra+gain s

def inspect (q b : Trace) : Track → Nat → Nat → Trace → Trace → Bool
  | [],_,_,p,a => p == q && a == b
  | t::s,w,d,p,a => t.good (w % 2^t.span) (d%15) p a &&
    inspect q b s (w >>> t.span) (d+t.extra) t.next t.mark

variable {p a q b u r : Trace} {w n d k : Nat} {x : Tape} {s z : Track}

theorem join (v : inspect q b s w d p a=true)
    (e : inspect u r z (w >>> length s) (d+gain s) q b=true) :
    inspect u r (s++z) w d p a=true := by
  induction s generalizing w d p a with
  | nil =>
    simp only [inspect,Bool.and_eq_true,beq_iff_eq] at v
    rw [v.1,v.2]
    exact e
  | cons t s ih =>
    rw [inspect,Bool.and_eq_true] at v
    rw [length,gain,Nat.shiftRight_add,←Nat.add_assoc] at e
    rw [List.cons_append,inspect,Bool.and_eq_true]
    exact ⟨v.1,ih v.2 e⟩

theorem advance (hn : 2≤n) (e : inspect q b s w d p a=true)
    (h : Ready x n p (15*k+d) a) (v : Window x n (length s) w.testBit) :
    Ready x (n+length s) q (15*k+d+gain s) b := by
  induction s generalizing w d p a n with
  | nil =>
    simp only [inspect,Bool.and_eq_true,beq_iff_eq] at e
    rw [←e.1,←e.2]
    exact h
  | cons t s ih =>
    rw [length] at v
    rw [inspect,Bool.and_eq_true] at e
    have l : Window x n t.span (w % 2^t.span).testBit := by
      intro i hi
      simp [v i (by omega),Nat.testBit_mod_two_pow,hi]
    have y := t.apply hn (by rw [show (15*k+d)%15=d%15 by omega];exact e.1) h l
    rw [length,gain,←Nat.add_assoc,←Nat.add_assoc (15*k+d),Nat.add_assoc (15*k) d t.extra]
    apply ih (by omega) e.2 (by rw [←Nat.add_assoc];exact y)
    intro i hi
    rw [Nat.add_assoc,v _ (by omega),Nat.testBit_shiftRight]

end Forward

def Ahead (x : Tape) (n k : Nat) :=
  trace (steps x (15*k)) n (15*k)=train pulse [] k ∧
  state (push (steps x (15*k))) n=cold

variable {x : Tape} {n k : Nat}

theorem ahead : Ready x n pulse (15*k) [cold] ↔ At x n pulse ∧ Ahead x n k := by
  have e : past pulse (15*k)=train pulse [] k := by
    unfold past part
    rw [show 15*k%15=0 by omega,show 15*k/15=k by omega]
    rfl
  constructor
  · intro h
    exact ⟨h.incoming,h.train.trans e,(future_cons.mp h.mark).1⟩
  · rintro ⟨h,g,j⟩
    exact ⟨rfl,h,g.trans e.symm,future_cons.mpr ⟨j,rfl⟩⟩

theorem run_path {s : Forward.Track} {w l r : Nat} (hn : 2≤n)
    (e : Forward.inspect pulse [cold] s w 0 pulse [cold]=true)
    (size : Forward.length s=l) (ticks : Forward.gain s=15*r)
    (u : At x n pulse) (h : Ahead x n k) (v : Window x n l w.testBit) :
    Ahead x (n+l) (k+r) := by
  subst l
  have f := Forward.advance (k:=k) hn e (ahead.mpr ⟨u,h⟩) v
  rw [ticks,Nat.add_zero,←Nat.mul_add] at f
  exact (ahead.mp f).2

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin
