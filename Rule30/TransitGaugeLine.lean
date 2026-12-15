import Rule30.TransitGaugeBoard

/-!
The very same row contains a sequence of comparison stations.
Every four ticks a station four cells farther west emits the
next result. The control threshold changes with the station.
-/
namespace Rule30.Transit.Gauge

def offset (x : Row) (d : Nat) : Row := fun j => x (j+4*↑d)
def time (n d : Nat) := 4*(n-d)+3
def site (d : Nat) : Int := 1+4*↑d

variable {x : Row} {m n d : Nat}

theorem run_offset (x : Row) (d t : Nat) (j : Int) :
    run (offset x d) t j=run x t (j+4*↑d) := by
  induction t generalizing j with
  | zero => rfl
  | succ t ih =>
    rw [run,run,step,step,ih,ih,ih,
      show j-1+4*↑d=j+4*↑d-1 by omega,show j+1+4*↑d=j+4*↑d+1 by omega]

theorem Holds.offset (h : Holds x (4*m) (4*n)) (f : d≤n) :
    Holds (Gauge.offset x d) (4*(m+d)) (4*(n-d)) := by
  constructor
  · intro j hj
    rw [Gauge.offset]
    by_cases e : j+4*↑d≤0
    · rw [h.left _ e,west,west]
      apply decide_eq_decide.mpr
      omega
    rw [h.right _ (by omega) (by omega),west]
    apply decide_eq_decide.mpr
    omega
  intro j hj hu
  rw [Gauge.offset,h.right _ (by omega) (by omega)]
  apply decide_eq_decide.mpr
  omega

theorem select_offset (x : Row) (f : d≤n) :
    select (offset x d) (4*(n-d))=select x (4*n) := by
  simp only [select,offset]
  rw [show (2:Int)+↑(4*(n-d):Nat)+4*↑d=2+↑(4*n:Nat) by omega,
    show (3:Int)+↑(4*(n-d):Nat)+4*↑d=3+↑(4*n:Nat) by omega,
    show (4:Int)+↑(4*(n-d):Nat)+4*↑d=4+↑(4*n:Nat) by omega]

theorem Holds.station (h : Holds x (4*m) (4*n)) (f : d≤n) :
    (order.eventually (Gauge.offset x d) ↔ n<m+2*d) ∧
    run x (time n d) (site d)=(!(decide (n<m+2*d) && select x (4*n))) := by
  have h' := h.offset f
  refine ⟨(order_detects h').trans (by omega),?_⟩
  have e := nand h'
  have eq : decide (n-d<m+d)=decide (n<m+2*d) := decide_eq_decide.mpr (by omega)
  rw [run_offset,select_offset _ f,eq] at e
  exact e

theorem board.line (a b : Nat) (v : Bool) (z : Row) (f : d≤b) :
    run (board a b v z) (time b d) (site d)=(!(decide (b<a+2*d) && v)) := by
  rw [((board.holds _ _ _ _).station f).2,(board.payload _ _ _ _).2]

/-- Starting from station d and moving west by one station takes
exactly four ticks. The output cells lie on a left-going ray. -/
theorem gap (n d : Nat) (f : d<n) :
    time n (d+1)+4=time n d ∧ site (d+1)=site d+4 := by
  unfold time site
  omega

end Rule30.Transit.Gauge
