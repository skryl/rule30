import Rule30.GridRevisitPhaseForkWakeSubtractHoldEpochRotorGateCheck

/-!
One 12-bit word recognizes four-bit underflow at all times. The
detector looks at unchanging ray coordinates and moves right by one
ordinary site per tick. There is no deadline or time filter in Mark.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Subtract.Delay.Hold.Epoch.Rotor.Gate
open HiddenTile (Strip)
open Ruler (frame)
set_option maxHeartbeats 2600000
set_option maxRecDepth 4400

def Mode.roll (s : Mode) (m : Nat) : Mode := Nat.rec s (fun _ a => a.next) m
def Placed (x : Row) (j : Int) (s : Mode) := Strip x (j-22) 22 s.seed
def Mark (x : Row) (j : Int) := Strip x (j-22) 12 0x1d1

variable {x : Row} {j : Int} {s : Mode} {w : Word} {b u : Bool}

theorem Placed.phase (h : Placed x j s) (a : Supply x j) (t : Nat) :
    Strip (frame x t) (j-22) 22 (s.phase t) :=
  fly h s.cycle.1 (a t)

theorem Placed.loop (h : Placed x j s) (a : Supply x j) (m : Nat) :
    Placed (frame x (272*m)) j (s.roll m) := by
  induction m with
  | zero => rw [Nat.mul_zero,Ruler.origin];exact h
  | succ m ih =>
    rw [Nat.mul_succ,Ruler.add]
    have v := ih.phase (a.tail m) 272
    rw [(s.roll m).cycle.2] at v
    exact v

private theorem match_word {n : Nat} (h : Strip x (j-22) 22 n) :
    Mark x j ↔ n%2^12=0x1d1 := by
  constructor
  · intro z
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_mod_two_pow]
    by_cases l : i<12
    · rw [decide_eq_true l,Bool.true_and,←h i (by omega),z i l]
    rw [decide_eq_false l,Bool.false_and,
      Nat.testBit_lt_two_pow (x:=0x1d1) (i:=i) (Nat.lt_of_lt_of_le
        (by decide : 0x1d1<2^12) (Nat.pow_le_pow_right (by decide) (by omega)))]
  exact h.trim (by decide)

theorem Placed.event (h : Placed x j s) (a : Supply x j) (t : Nat) :
    Mark (frame x t) j ↔ t%272=151 ∧ (s.roll (t/272)).fires=true := by
  let m := t/272
  let d := t%272
  have e : t=272*m+d := by unfold m d;omega
  have p := (h.loop a m).phase (a.tail m) d
  rw [←Ruler.add,←e] at p
  rw [match_word p]
  exact (s.roll m).pattern ⟨d,by unfold d;omega⟩

theorem Mode.running (w : Word) (m : Nat) :
    (Mode.run w).roll m=Mode.run (w.roll m) := by
  induction m with
  | zero => rfl
  | succ m ih => exact congrArg Mode.next ih

theorem Mode.blocked (w : Word) (m : Nat) :
    ∃v,(Mode.block w).roll m=Mode.block v ∧ v.low=w.low.roll m := by
  induction m with
  | zero => exact ⟨w,rfl,rfl⟩
  | succ m ih =>
    obtain ⟨v,e,z⟩ := ih
    exact ⟨v.alternate,congrArg Mode.next e,congrArg Reg.next z⟩

theorem Mode.holding (b u : Bool) (m : Nat) :
    ∃v,(Mode.hold b u).roll m=Mode.hold b v := by
  induction m with
  | zero => exact ⟨u,rfl⟩
  | succ m ih =>
    obtain ⟨v,e⟩ := ih
    exact ⟨!v,congrArg Mode.next e⟩

theorem At.alarm (h : At x j w) (a : Supply x j) (t : Nat) :
    Mark (frame x t) j ↔ t%272=151 ∧ (w.roll (t/272)).value=0 := by
  have e : Placed x j (.run w) := h
  rw [e.event a,Mode.running,Mode.fires,Word.zeroAll,decide_eq_true_eq]

theorem At.when (h : At x j w) (a : Supply x j) (t : Nat) :
    Mark (frame x t) j ↔ t%4352=272*w.value+151 := by
  rw [h.alarm a,(w.arithmetic _).1]
  have v := w.spec.2.2.2.1
  omega

theorem Placed.blocked (h : Placed x j (.block w)) (a : Supply x j) (t : Nat) :
    ¬Mark (frame x t) j := by
  obtain ⟨v,e,_⟩ := Mode.blocked w (t/272)
  rw [h.event a,e]
  exact fun q=>Bool.false_ne_true q.2

theorem Placed.no_alarm (h : Placed x j (.hold b u)) (a : Supply x j) (t : Nat) :
    ¬Mark (frame x t) j := by
  obtain ⟨v,e⟩ := Mode.holding b u (t/272)
  rw [h.event a,e]
  exact fun q=>Bool.false_ne_true q.2

theorem Placed.held (h : Placed x j (.hold b u)) (a : Supply x j) (m : Nat) :
    frame x (272*m) (j-22)=b ∧ frame x (272*m+148) (j-21)=false := by
  obtain ⟨v,e⟩ := Mode.holding b u m
  have p := h.loop a m
  rw [e] at p
  have q := p 0 (by decide)
  have z := p.phase (a.tail m) 148 1 (by decide)
  rw [Int.natCast_zero,Int.add_zero] at q
  rw [←Ruler.add,show j-22+↑(1:Nat)=j-21 by omega] at z
  exact ⟨q.trans (Mode.held b v).1,z.trans (Mode.held b v).2⟩

end Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Subtract.Delay.Hold.Epoch.Rotor.Gate
