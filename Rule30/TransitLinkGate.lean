import Rule30.TransitLinkClock

/-!
The first nonzero pair to the right of the target in an odd launch
encodes the source bit. Between them is a blank interval in both
phases. This gives a physical controlled toggle at a fixed positive
delay no longer than a launch period. It holds for arbitrary gaps
between consecutive carry rays.
-/
namespace Rule30.Transit.Link
open Ruler (frame)

def skip (x : Row) (p : Nat) (r : Nat → Int) (i : Nat) :=
  search (frame x (period p i)) (r (i+1)) (r i)
def delay (x : Row) (p : Nat) (r : Nat → Int) (i : Nat) := skip x p r i + 1
def result (x : Row) (p : Nat) (r : Nat → Int) (i q : Nat) :=
  frame x (time p i q+delay x p r i) (r (i+1))

variable {x : Row} {p i t : Nat} {r : Nat → Int}

theorem Level.probe (h : Level x p r i) :
    let s := skip x p r i
    r (i+1)+2*s+1≤r i ∧ Quiet (frame x (period p i)) (r (i+1)) s ∧
      pulse (frame x (period p i)) (r (i+1)) s=true := by
  have v := h.on 0
  rw [source,launch,time,show 2*0+1=1 by rfl,Nat.mul_one] at v
  exact find (h.rays.lower i) v

/-- Only the OR of these two physical cells is required. In general the
rightmost carry itself is farther away. No isolated edit there is assumed. -/
theorem Level.packet (h : Level x p r i) (q : Nat) :
    Quiet (launch x p i q) (r (i+1)) (skip x p r i) ∧
      pulse (launch x p i q) (r (i+1)) (skip x p r i)=source x p r i q := by
  obtain ⟨u,v,w⟩ := h.probe
  rcases show q=2*(q/2) ∨ q=2*(q/2)+1 by omega with e|e
  · rw [e,h.off]
    constructor
    · intro j l a
      rw [h.even _ j l,h.blank _ (by omega)]
    rw [pulse,h.even _ _ (by omega),h.even _ _ (by omega),
      h.blank _ (by omega),h.blank _ (by omega)]
    rfl
  rw [e,h.on]
  constructor
  · intro j l a
    rw [h.odd _ _ l,v _ l a]
  rw [pulse,h.odd _ _ (by omega),h.odd _ _ (by omega)]
  exact w

theorem Level.before (h : Level x p r i) (q : Nat) (early : t<delay x p r i) :
    frame x (time p i q+t) (r (i+1))=target x p r i q := by
  rw [Ruler.add]
  exact (h.packet q).1.hold (by unfold delay at early;omega)

theorem Level.cnot (h : Level x p r i) (q : Nat) :
    result x p r i q=(target x p r i q ^^ source x p r i q) := by
  rw [result,Ruler.add,delay]
  exact ((h.packet q).1.write).trans (by rw [(h.packet q).2];rfl)

theorem Level.bounded (h : Level x p r i) :
    0<delay x p r i ∧ delay x p r i≤period p i := by
  constructor
  · exact Nat.zero_lt_succ _
  apply Nat.le_of_not_gt
  intro late
  have e (q : Nat) : target x p r i (q+1)=target x p r i q := by
    rw [target,launch,time.next,h.before _ late]
  have u := h.toggle 0
  rw [e 1,e 0,h.start.2] at u
  contradiction

theorem Level.handoff (h : Level x p r i) (q : Nat) :
    target x p r i (q+1)=(result x p r i q ^^ bias x p r i) := by
  rw [h.turn,h.cnot]

theorem Level.held (h : Level x p r i) (q : Nat) (early : t<delay x p r i) :
    frame x (time p i (q+1)+t) (r (i+1))=(result x p r i q ^^ bias x p r i) := by
  rw [h.before _ early,h.handoff]

/-- The signed output of every odd launch serves as the literal
control at the very next launch of the higher address. -/
theorem Level.cascade (h : Level x p r i) (q : Nat) :
    source x p r (i+1) (q+1)=(result x p r i (2*q+1) ^^ bias x p r i) := by
  rw [← h.handoff,source,launch,time.raise,Nat.mul_succ]
  rfl

/-- On a fixed nonempty finite seed, every sufficiently high pair
of neighbors in the sparse register supports the recurring gate. -/
theorem unbounded {a b : Int} (e : Center.Edge x a) (stop : ∀ j>b, x j=false)
    (p : Nat) (pos : 0<p) :
    ∃ r I, Front.Rays x p r ∧ ∀ i, I≤i → Level x p r i := by
  obtain ⟨r,h,_⟩ := Front.finite e stop p pos
  exact ⟨r,(r 0+2-a).toNat,h,fun _ lo => Level.high h e (by omega)⟩

end Rule30.Transit.Link
