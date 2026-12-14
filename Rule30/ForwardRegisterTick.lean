import Rule30.ForwardRegisterAction
import Rule30.TransitSenseGate

/-!
The net full-degree toggle implies a single physical clock tick
within the operation at which the OR of the two driving cells has
full degree. The tick is the same on every visit, for every setting
of the raw high register. Its truth table need not be the net one.
-/
namespace Rule30.ForwardRegister
open RingScan
open Arithmetic (Agree)
open ForwardQuarter (drive)
open ForwardWall (Through seek)
open Transit.Lag (full)

namespace Board
def live (b : Board) (g t : Nat) (v : Tape) := steps (b.code g v (fun _ => false)) t
def trigger (b : Board) (g t : Nat) (v : Tape) := drive (b.live g t v) b.u
def running (b : Board) (g t : Nat) (v : Tape) := b.live g t v b.u
def active (b : Board) (g t : Nat) := full b.n (b.trigger g t) (b.flow 0)
def tick (b : Board) (g : Nat) := seek (b.active g) 0 (b.P-g)

variable {b : Board} {g t k : Nat} {y v w : Tape}

theorem same_phase (b : Board) (e : Agree b.n v w) : b.phase v=b.phase w := by
  have z : Ruler.Tapped.Flow.word v b.n=Ruler.Tapped.Flow.word w b.n := by
    rw [Ruler.Tapped.Flow.word,Ruler.Tapped.Flow.word]
    congr 1
    funext i
    exact e i i.isLt
  rw [phase,phase,z]

theorem trigger_low (b : Board) (g t : Nat) : Controlled.Small b.n (b.trigger g t) := by
  intro v w e
  unfold trigger live code
  rw [b.same_phase e]

theorem off (b : Board) (g : Nat) : b.running g 0=fun _ => false := by
  funext v
  exact congrFun (b.code_high g v (fun _ => false)) 0

theorem Valid.tick_step (h : b.Valid) (g t : Nat) :
    b.running g (t+1)=fun v => b.running g t v ^^ b.trigger g t v := by
  funext v
  unfold running trigger live
  rw [steps,ForwardQuarter.update _ (Nat.le_trans (by decide) h.base)]

theorem Valid.internal (h : b.Valid) (y : Tape) (t : Nat) :
    steps y (t+1) b.u=(steps y t b.u ^^ drive (steps y t) b.u) :=
  ForwardQuarter.update _ (Nat.le_trans (by decide) h.base)

end Board

private theorem zero (n : Nat) (v : Tape) : full n (fun _ => false) v=false := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

namespace Clock
variable {b : Board} {g t k : Nat} {y v : Tape}

theorem total (h : Clock b g) :
    b.running g (b.P-g)=b.test b.n := by
  funext v
  exact (h.apply v (fun _ => false)).trans (Bool.false_xor _)

theorem some_tick (h : Clock b g) : ∃ t<b.P-g, b.active g t=true := by
  suffices ∀ n, full b.n (b.running g n) (b.flow 0)=true → ∃ t<n, b.active g t=true by
    apply this
    rw [h.total]
    exact h.valid.odd _
  intro n
  induction n with
  | zero => rw [b.off,zero];intro e;contradiction
  | succ n ih =>
    rw [h.valid.tick_step,Transit.Sense.full_sum]
    intro z
    by_cases e : b.active g n=true
    · exact ⟨n,Nat.lt_succ_self n,e⟩
    change (_ ^^ b.active g n)=true at z
    rw [Bool.eq_false_iff.mpr e,Bool.xor_false] at z
    obtain ⟨t,a,d⟩ := ih z
    exact ⟨t,by omega,d⟩

theorem tick (h : Clock b g) :
    b.tick g<b.P-g ∧ full b.n (b.trigger g (b.tick g)) (b.flow 0)=true := by
  obtain ⟨t,a,z⟩ := h.some_tick
  have w := ForwardQuarter.search (m:=0) (b.active g) a (by simpa using z)
  rw [Nat.zero_add] at w
  exact w.2

theorem local_control (h : Clock b g) (e : b.Loaded g y k) (l : Agree b.n (b.low y) v)
    (t : Nat) : drive (steps y t) b.u=b.trigger g t v := by
  have r : Through y (b.code g v (fun _ => false)) (b.u-1) := by
    have a := h.determined e
    intro j hj
    have := h.valid.base
    have z : j<b.u := by omega
    have w := congrFun a j
    unfold Board.code Board.plant at w ⊢
    rw [if_pos z] at w ⊢
    rw [←b.same_phase l]
    exact w.symm
  have := h.valid.base
  rw [drive,(r.time t) _ (Nat.le_refl _),(r.time t) (b.u-2) (by omega)]
  rfl

theorem pair (h : Clock b g) {a d : Nat} (r : a<d) (s : d<b.n) :
    ∃ x l p z, Transit.Lag.Polar (b.trigger g (b.tick g)) x a d l p z :=
  Transit.Lag.gate h.tick.2 r s

end Clock
end Rule30.ForwardRegister
