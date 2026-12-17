import Rule30.BobbinStation

/-! Replacement of a future controller preserves all already-issued
writes, including the complete positive register at every earlier tick.
An isolated comparison can change any one register cell after the prefix. -/
namespace Rule30.Quad.Command.BobbinStation
open Motion (Tape)
open Stream (wire)
open Fresh (assign)
set_option Elab.async false
set_option maxHeartbeats 1000000

def Same (x y : Row) := ∀ i : Int, 0<i → x i=y i

variable {x y : Row} {p q : Bool} {op : Op} {s : List Op} {v w : Tape}

theorem coast (e : ∀ i : Int, -271≤i → x i=y i) (t : Nat) :
    ∀ i : Int, -271+t≤i → run x t i=run y t i := by
  induction t with
  | zero => exact e
  | succ t ih =>
    intro i hi
    rw [run,run,Rule30.step,Rule30.step,ih _ (by omega),ih _ (by omega),ih _ (by omega)]

theorem previous (h : Input x (controller op v) p) (g : Input y (controller op w) q)
    (e : Same x y) (t : Nat) (b : t≤272) : Same (run x t) (run y t) := by
  have z : ∀ i : Int, -271≤i → x i=y i := by
    intro i l
    by_cases u : 0<i
    · exact e _ u
    have a := (h.block (i+271).toNat (by omega)).symm.trans
      (g.block (i+271).toNat (by omega))
    rwa [show (-271:Int)+↑(i+271).toNat=i by omega] at a
  exact fun i hi => coast z t i (by omega)

theorem earlier (h : Input x (wire s v) p) (g : Input y (wire s w) q)
    (e : Same x y) (t : Nat) (b : t≤s.length*272) : Same (run x t) (run y t) := by
  induction s generalizing x y t p q with
  | nil =>
    simp at b
    subst t
    exact e
  | cons o s ih =>
    rw [Stream.wire] at h g
    rw [List.length_cons,Nat.succ_mul] at b
    by_cases c : t≤272
    · exact previous h g e t c
    rw [show t=272+(t-272) by omega,run_add,run_add]
    exact ih h.round g.round (previous h g e 272 (by decide)) _ (by omega)

theorem Same.set (e : Same x y) (i : Int) (a : Bool) :
    Same (assign x i a) (assign y i a) := by
  intro j hj
  rw [assign,assign,e _ hj]

/-- After a verified prefix a one-cell comparison still presents a
legal station. No edit occurs in the primary orbit. -/
theorem change (h : Input x (wire s v) p) (i : Int) (lo : 7≤i) (a : Bool) :
    ∃ d, Input (assign (run x (s.length*272)) i a) v d := by
  obtain ⟨d,k⟩ := Stream.passage h
  exact ⟨d,Recall.keep k lo a⟩

/-- Extend a first stage by an arbitrary number of lossless transfers.
The new observation compares the same site after the last transfer. -/
def waits (n : Nat) := List.replicate n Op.keep
def extend (s : List Op) (n : Nat) := s++waits n

theorem exit (h : Input x (supply (extend s n)) p) (ok : Op.erase∉s) (t : Nat) :
    Pair.detector.fires (run x t) ↔
      t=s.length*272+n*272 ∧ run x (s.length*272) 6=true := by
  have ht : (extend s n).length=s.length+n := by simp [extend,waits]
  have good : Op.erase∉extend s n := by simp [extend,ok,waits,List.mem_replicate]
  rw [alarm h good,ht,Nat.add_mul,run_add]
  rw [supply,extend,Stream.linked] at h
  obtain ⟨d,k⟩ := Stream.passage h
  have e := Stream.held (s:=waits n) (Stream.straight n) k
  rw [show (waits n).length=n by simp [waits]] at e
  rw [e.data,k.data]

end Rule30.Quad.Command.BobbinStation
