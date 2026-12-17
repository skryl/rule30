import Rule30.LampColumnTest

/-!
A 25-state listener. For every input stream, bit k of the proof
annotation of a state indicates a suffix matching the first k taps.
Only the 25 states and the two transitions per state are needed at
runtime. The listener can start at any tick without a warm-up counter.
-/
namespace Rule30.Quick.LampColumn

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

abbrev State := Fin 25

private def flags (s : State) : Nat :=
  match s.val with
  | 0 => 0x1 | 1 => 0x3 | 2 => 0x5 | 3 => 0xb | 4 => 0x15
  | 5 => 0x2b | 6 => 0x55 | 7 => 0xab | 8 => 0x155 | 9 => 0x201
  | 10 => 0x403 | 11 => 0x805 | 12 => 0x1001 | 13 => 0x100b | 14 => 0x2001
  | 15 => 0x2015 | 16 => 0x4001 | 17 => 0x4003 | 18 => 0x402b | 19 => 0x8001
  | 20 => 0x8005 | 21 => 0x8055 | 22 => 0x10001 | 23 => 0x20003 | _ => 0x40005

def advance (s : State) (v : Bool) : State :=
  let pair : State × State :=
    match s.val with
    | 0 => (0,1) | 1 => (2,1) | 2 => (0,3) | 3 => (4,1) | 4 => (0,5)
    | 5 => (6,1) | 6 => (0,7) | 7 => (8,1) | 8 => (9,7) | 9 => (0,10)
    | 10 => (11,1) | 11 => (12,13) | 12 => (14,1) | 13 => (15,1) | 14 => (16,17)
    | 15 => (16,18) | 16 => (19,1) | 17 => (20,1) | 18 => (21,1) | 19 => (22,1)
    | 20 => (22,3) | 21 => (22,7) | 22 => (0,23) | 23 => (24,1) | _ => (0,3)
  if v then pair.2 else pair.1

/-- State after t samples, starting with the sample at time zero. -/
def feed (stream : Nat → Bool) : Nat → State
  | 0 => 0
  | t+1 => advance (feed stream t) (stream t)

private theorem table : ∀ s : State,
    (flags s).testBit 0=true ∧ ((flags s).testBit 18=true ↔ s=24) ∧
    ∀ v : Bool, ∀ k : Fin 18, (flags (advance s v)).testBit (k.val+1)=true ↔
      (flags s).testBit k.val=true ∧ tap k.val v := by decide +kernel

private theorem suffix (stream : Nat → Bool) (t k : Nat) (l : k≤18) :
    (flags (feed stream t)).testBit k=true ↔
      ∃ j, t=j+k ∧ ∀ i<k, tap i (stream (j+i)) := by
  induction k generalizing t with
  | zero =>
    exact iff_of_true (table _).1 ⟨t,rfl,by omega⟩
  | succ k ih =>
    cases t with
    | zero =>
      exact iff_of_false
        ((show ∀ i : Fin 18, (flags 0).testBit (i.val+1)≠true by decide +kernel)
          ⟨k,l⟩) (by rintro ⟨j,e,_⟩;omega)
    | succ t =>
      rw [feed,(table (feed stream t)).2.2 (stream t) ⟨k,l⟩]
      change (_ ∧ tap k (stream t)) ↔ _
      rw [ih t (by omega)]
      constructor
      · rintro ⟨⟨j,rfl,f⟩,m⟩
        refine ⟨j,by omega,?_⟩
        intro i hi
        by_cases e : i=k
        · rw [e];exact m
        exact f i (by omega)
      rintro ⟨j,e,f⟩
      exact ⟨⟨j,by omega,fun i hi => f i (by omega)⟩,by rw [show t=j+k by omega];exact f k (by omega)⟩

/-- No estimate of the sampling time enters the two-way transition. -/
theorem recognizes (stream : Nat → Bool) (t : Nat) :
    feed stream t=24 ↔ ∃ j, t=j+18 ∧ ∀ i<18, tap i (stream (j+i)) :=
  (table _).2.1.symm.trans (suffix _ _ _ (by decide))

/-- At elapsed time t the listener has just consumed sample t. -/
def listener (z : Row) (t : Nat) := feed (fun j => run z j 1) (t+1)

theorem reacts (z : Row) (t : Nat) :
    listener z (t+1)=advance (listener z t) (run z (t+1) 1) := rfl

theorem delay (z : Row) (t : Nat) :
    listener z t=24 ↔ ∃ r, t=r+17 ∧ report (run z r) := by
  simp only [listener,recognizes,report,reads,←run_add]
  apply exists_congr
  intro r
  exact and_congr_left (by intro;omega)

end Rule30.Quick.LampColumn
