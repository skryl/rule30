import Rule30.DoubleRelayBobbinTrackPulsePortGate

/-! The same column identifies the start of every active round.
A live data bit controls the interval until the next one. -/
namespace Rule30.DoubleRelay.Bobbin.Track.PulsePort
open ForwardLoom.B75.Pulse
set_option Elab.async false

def beat (x : Row) := x 2=true ∧ step x 2=true ∧ run x 2 2=false
def beatCode (s : Nat) (c : Bool) : Bool :=
  s.testBit 1 && localRule (s.testBit 0) (s.testBit 1) (s.testBit 2) &&
    !localRule (localRule c (s.testBit 0) (s.testBit 1))
      (localRule (s.testBit 0) (s.testBit 1) (s.testBit 2))
      (localRule (s.testBit 1) (s.testBit 2) (s.testBit 3))

theorem beat_read (x : Row) : beat x ↔ beatCode (packet x) (x 0)=true := by
  change (x 2=true ∧ localRule (x 1) (x 2) (x 3)=true ∧
    localRule (localRule (x 0) (x 1) (x 2))
      (localRule (x 1) (x 2) (x 3)) (localRule (x 2) (x 3) (x 4))=false) ↔
        beatCode (bits (x 1) (x 2) (x 3) (x 4) (x 5)) (x 0)=true
  generalize x 0 = a, x 1 = b, x 2 = d, x 3 = e, x 4 = f, x 5 = g
  revert a b d e f g
  decide +kernel

variable {x : Row} {b : Bool} {k : Nat}

theorem phase (h : Stage x b k) (l : k<8) :
    beat x ↔ k=7 ∧ b=false := by
  have z := h.1 0
  simp only [Int.natCast_zero,Int.neg_zero,head] at z
  rw [beat_read,z]
  exact (by decide +kernel : ∀p : Bool,∀j : Fin 8,∀s : Fin 32,
    (mask p j.val).testBit s.val=true →
      (beatCode s.val (clock j.val)=true ↔ j.val=7 ∧ p=false))
    b ⟨_,l⟩ ⟨_,bound _⟩ h.2

def First (x : Row) (n : Nat) :=
  beat (run x n) ∧ ∀i,i<n → ¬beat (run x i)

theorem quiet (h : Ready x) (i : Nat) (l : i<7) :
    ¬beat (run x i) := by
  rw [phase (h.through i (by omega)) (by omega)]
  exact fun z => Nat.ne_of_lt l z.1

theorem off (h : Ready x) (u : event (packet x)=false) : First x 7 :=
  ⟨(phase (h.through 7 (by decide)) (by decide)).mpr ⟨rfl,u⟩,quiet h⟩

theorem gate.clock (h : gate x b) : First x (if b then 12 else 4) := by
  have w (i : Nat) (e : i≤4) := phase (h.through i (by omega)) (by omega)
  cases b with
  | false =>
    change First x 4
    refine ⟨(w 4 (by decide)).mpr ⟨rfl,rfl⟩,?_⟩
    intro i l g
    have k := ((w i (by omega)).mp g).1
    omega
  | true =>
    change First x 12
    have a : event (packet (run x 5))=false := by
      unfold event
      apply decide_eq_false
      intro z
      have g := h.last.2
      rw [←nextBit (run x 5),z] at g
      contradiction
    obtain ⟨r,f⟩ := off h.reset a
    rw [←run_add] at r
    refine ⟨r,?_⟩
    intro i l
    by_cases e : i≤4
    · exact fun v => Bool.noConfusion ((w i e).mp v).2
    have k := f (i-5) (by omega)
    rw [←run_add,show 5+(i-5)=i by omega] at k
    exact k

theorem renewal (h : Ready x) :
    First x (if event (packet x) then 15 else 7) := by
  cases e : event (packet x) with
  | false => exact off h e
  | true =>
    have z : packet x=19 := of_decide_eq_true e
    have d := (load h (Or.inr z)).clock
    rw [e] at d
    change First (run x 3) 12 at d
    change First x 15
    refine ⟨?_,?_⟩
    · rw [show (15:Nat) = 3+12 by decide,run_add]
      exact d.1
    intro i l
    by_cases u : i<3
    · exact quiet h i (by omega)
    have b := d.2 (i-3) (by omega)
    rw [←run_add,show 3+(i-3)=i by omega] at b
    exact b

theorem align (h : Ready x) {t : Nat} (u : beat (run x t)) : Ready (run x (t+1)) := by
  have v := phase ((h.laps (t/8)).through (t%8) (by omega)) (by omega)
  rw [←run_add,Nat.div_add_mod] at v
  have := (v.mp u).1
  rw [show t+1=8*(t/8+1) by omega]
  exact h.laps _

theorem repeats (h : Ready x) (t : Nat) :
    ∃j,t≤j ∧ j≤t+15 ∧ beat (run x j) := by
  let m := t/8
  let d := if event (packet (run x (8*m))) then 15 else 7
  have a : 7≤d ∧ d≤15 := by unfold d; split <;> decide
  have l : t≤8*m+7 ∧ 8*m≤t := by unfold m; omega
  refine ⟨8*m+d,by omega,by omega,?_⟩
  rw [run_add]
  exact (renewal (h.laps m)).1

end Rule30.DoubleRelay.Bobbin.Track.PulsePort
