import Rule30.CompassLedgerStack

/-! Exact effects of complete packets, including the last wait
strobe when the new opening is loaded by the third input row. -/
namespace Rule30.Rotor.Front.Pair.Compass.Ledger
open CTS (Program)

variable {p : Program}

def settle (m : Mode p) (s g : Nat) : State p :=
  match m with
  | .seek .. => state m (pile g s)
  | .wait i =>
    if s=0 then armed (.main (rotate i) true) false 0 g 0
    else waiting i s
  | _ => state m (List.replicate s false)

def effect (o : Order p) (s g w : Nat) := settle o.next (s+w*o.fee.units) g

theorem ignore (a : State p) (l : Letter) (h : tick a l=a) (g : Nat) :
    (List.replicate g l).foldl tick a=a := by
  induction g with
  | zero => rfl
  | succ g ih => rw [List.replicate_succ,List.foldl_cons,h,ih]

theorem closing (m : Mode p) (s g : Nat) (f : Fee p) :
    tick ((List.replicate g Letter.put).foldl tick
      (release (⟨m,List.replicate s false,false,f⟩ : State p))) .close=settle m s g := by
  cases m with
  | seek j b r => rw [restore _ j b r (by rfl)];rfl
  | wait i =>
    cases s with
    | zero => rw [restore _ (.main (rotate i) true) false 0 (by rfl)];rfl
    | succ s =>
      rw [List.replicate_succ,ignore _ _ (by rfl)]
      simp [tick,release,settle,waiting,List.replicate_succ]
  | stop | alarm => rw [ignore _ _ (by rfl)];rfl

theorem turn_tick (a : State p) : tick a .turn=turn a := rfl

theorem release_tick (a : State p) : tick a .release=release a := rfl

theorem rise (j : Job p) (b : Bool) (r : Fin 7) (d s g w : Nat) (h : d<g) :
    feed g w (armed j b r d s)=effect (record j b (inc r)) s g w := by
  simp only [feed,packet,List.foldl_append,compare,decide_eq_true h,
    List.foldl_cons,List.foldl_nil,push]
  have e : d-g=0 := by omega
  simp only [turn_tick,turn,e,pile,
    List.replicate_zero,List.nil_append,if_true,order,List.replicate_append_replicate]
  rw [release_tick,closing,Nat.add_comm]
  rfl

theorem spend (i : Slot p) (n g w : Nat) :
    feed g w (waiting i (n+1))=settle (.wait i) n g := by
  unfold feed packet
  simp only [List.foldl_append,List.foldl_cons,List.foldl_nil,
    ignore (waiting i (n+1)) .take (by rfl),push]
  rw [show tick (waiting i (n+1)) .turn=waiting i n from by
    simp [waiting,tick,turn,state,List.replicate_succ]]
  simp only [waiting,state,Fee.units,Nat.mul_zero,List.replicate_zero,List.nil_append]
  exact closing ..

theorem frozen (m : Mode p) (z : List Bool) (g w : Nat)
    (h : m=.stop ∨ m=.alarm) : feed g w (state m z)=state m z := by
  rcases h with rfl|rfl <;>
    simp only [feed,packet,List.foldl_append,List.foldl_cons,List.foldl_nil] <;>
    rw [ignore _ .take (by rfl),ignore _ .bar (by rfl),ignore _ .put (by rfl)] <;> rfl

end Rule30.Rotor.Front.Pair.Compass.Ledger
