import Rule30.BobbinRelayRailFifteenBranchPickFlipOp

/-!
All 36 one-bit state and counter tables use 4585 rays. Before the
shared debit each table adds 30, 31 or 32 pulses. An update spends
31 pulses and hence subtracts one, holds, or adds one. The guard
excludes only a decrement at zero. No table stores the old state.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Flip.Machine
open RingScan Carry Shadow.Control Counter
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

def layout : List Op → Tape
  | [] => fun _ => false
  | o::z => Rec.concat o.block 917 (layout z)

def record (t : Table) := layout (compile t)
def Here (x : Tape) (n : Nat) (z : List Op) := Window x n (917*z.length) (layout z)

variable {x : Tape} {n i j : Nat} {b : Bool} {o : Op} {z : List Op} {t : Table}

theorem split : Here x n (o::z) ↔ Window x n 917 o.block ∧ Here x (n+917) z := by
  unfold Here
  rw [List.length_cons]
  constructor
  · intro w
    refine ⟨fun k l => (w k (by omega)).trans (if_pos l),fun k l => ?_⟩
    rw [Nat.add_assoc,w _ (by omega),layout,Rec.concat,if_neg (by omega),Nat.add_sub_cancel_left]
  rintro ⟨v,w⟩ k l
  rw [layout,Rec.concat]
  split
  · exact v _ (by omega)
  rw [show n+k=n+917+(k-917) by omega,w _ (by omega)]

theorem execute (h : At x n (line b i)) (w : Here x n z) :
    At x (n+917*z.length) (line (effect b z).1 (i+6*z.length+(effect b z).2)) := by
  induction z generalizing n b i with
  | nil => exact h
  | cons o z ih =>
    obtain ⟨v,w⟩ := split.mp w
    have a := ih (o.run h v) w
    simp only [List.length_cons,effect]
    rw [show n+917*(z.length+1)=n+917+917*z.length by omega,
      show i+6*(z.length+1)+(o.gain b+(effect (o.next b) z).2)=
        i+6+o.gain b+6*z.length+(effect (o.next b) z).2 by omega]
    exact a

theorem grow (h : At x n (line b i)) (w : Window x n 4585 (record t)) :
    At x (n+4585) (line (t b).1 (i+30+(t b).2.val)) := by
  have r := execute (z:=compile t) h w
  rw [correct,cost] at r
  exact r

theorem dropPulses (h : At x n (line b i)) (l : j≤i) :
    At (passes x (15*j)) n (line b (i-j)) := by
  induction j generalizing i x with
  | zero => exact h
  | succ j ih =>
    cases i with
    | zero => omega
    | succ i =>
      rw [show 15*(j+1)=15+15*j by omega,passes_add,Nat.succ_sub_succ_eq_sub]
      exact ih (extra h).2 (by omega)

theorem preserveOne (h : At x n (line b i)) (w : Here x n z) (l : 1≤i) :
    Here (passes x 15) n z := by
  induction z generalizing n b i with
  | nil => exact fun j hj => False.elim (Nat.not_lt_zero _ hj)
  | cons o z ih =>
    obtain ⟨v,w⟩ := split.mp w
    cases i with
    | zero => omega
    | succ i =>
      exact split.mpr ⟨o.preserve (extra h).1 v,ih (o.run h v) w (by omega)⟩

theorem preserve (h : At x n (line b i)) (w : Window x n 4585 (record t)) (l : j≤i) :
    Window (passes x (15*j)) n 4585 (record t) := by
  induction j generalizing i x with
  | zero => exact w
  | succ j ih =>
    cases i with
    | zero => omega
    | succ i =>
      rw [show 15*(j+1)=15+15*j by omega,passes_add]
      exact ih (extra h).2 (preserveOne (z:=compile t) h w (by omega)) (by omega)

theorem update (h : At x n (line b i)) (w : Window x n 4585 (record t))
    (ok : 0<i+(t b).2.val) :
    At (passes x 465) (n+4585) (line (t b).1 (i+(t b).2.val-1)) := by
  have z := dropPulses (j:=31) (grow h w) (by omega)
  rwa [show i+30+(t b).2.val-31=i+(t b).2.val-1 by omega] at z

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Flip.Machine
