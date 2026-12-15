import Rule30.DoubleRelayBeacon
import Rule30.DoubleRelayPortFlowColumn

/-! One physical command stream and a phase-independent labelling of the
station head. The two permitted inputs differ only at site −2. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Serial.Alternate.Beacon
open Two.Feedback Control Routing.Op Ruler
set_option Elab.async false

open Beat (trace)
open PeriodTest.Pulse

abbrev script (d : Data) := Flow.script (send d)
abbrev input (d : Data) := Flow.input (send d)
abbrev Gate (d : Data) := Flow.Gate (send d)
abbrev Path (d : Data) (i : Nat) (x : Row) (b : Bool) :=
  Flow.Path (send d) i x (signal d b)
def encodeInput (d : Data) :=
  Stream.compile (script d) 1 (turns d) (fun w => initialBit (w.headD false))

def high (q : State) := decide (q=0) || symbol q
def arrival (d : Data) (b : Bool) (k : Nat) := 6566*index d b k+6034

theorem repeats (d : Data) : Stream.Repeats (script d) 1 (turns d) := by
  refine ⟨by unfold turns;omega,?_⟩
  rintro (_|i) h
  · omega
  rw [show i+1+turns d=turns d+i+1 by omega]
  have e := againAt d 1 i
  rw [Nat.one_mul] at e
  simp only [script,Flow.script,Flow.operation,e]

theorem built (d : Data) (b : Bool) : (encodeInput d).row [b,true]=input d b := by
  rw [encodeInput,(repeats _).built];rfl

theorem single (d : Data) (j : Int) : input d false j≠input d true j ↔ j= -2 :=
  Stream.single _ _

theorem selector (d : Data) (b : Bool) (k : Nat) :
    signal d b (k*turns d)=pending (swap b k) := by
  rw [signal,result,cycle,atPhase,Nat.mul_mod_left,start];rfl

theorem continuation {d : Data} (g : Good d) {k : Nat} {x : Row} {b : Bool}
    (h : Gate d (k*turns d) x (pending b)) : Path d (k*turns d) x b := by
  have e := selector d b 0
  rw [Nat.zero_mul,show swap b 0=b by simp [swap]] at e
  rw [←e] at h
  apply Flow.Gate.path h
  intro i
  rw [againAt,next d g]

theorem track (d : Data) (g : Good d) (b : Bool) :
    Path d 0 (run (input d b) 663) b := by
  have h := Flow.loaded (send d) b
  rw [←Nat.zero_mul (turns d)] at h
  have e := continuation g h
  rwa [Nat.zero_mul] at e

theorem decoded (d : Data) (b : Bool) (n : Nat) :
    (queue d b n).head?=some (high (signal d b n)) := by
  have c : ∀ r q : State,r=0 ∨ r=2 ∨ r=3 → q≠0 → symbol q=high (exchange r q) := by decide +kernel
  rw [(alive d b n).2,signal,code]
  apply congrArg some
  exact c _ _ (by unfold key;split;exact .inr (.inr rfl);split;exact .inr (.inl rfl);exact .inl rfl) (alive _ _ _).1

theorem read (d : Data) (g : Good d) (b : Bool) (n : Nat) :
    let x := run (input d b) (returnTime n)
    code d (atPhase d n) (Pent.read x)=result d b n ∧
    (queue d b n).head?=some (high (Pent.read x)) := by
  dsimp only
  rw [show returnTime n=writeTime n+5903 by unfold returnTime writeTime;omega,run_add,
    ((track d g b).written n).arrival.2.readout]
  exact ⟨inverse _ _ _,decoded d b n⟩

theorem events (d : Data) (g : Good d) (b : Bool) (t : Nat) :
    complete (trace ((encodeInput d).row [b,true])) t ↔ ∃ k,t=arrival d b k := by
  rw [built,(track d g b).column]
  constructor
  · rintro ⟨n,e,z⟩
    obtain ⟨k,rfl⟩ := (hits d g b n).mp z
    exact ⟨k,e⟩
  rintro ⟨k,e⟩
  exact ⟨index _ _ k,e,(hits _ g _ _).mpr ⟨k,rfl⟩⟩


theorem orderTime (d : Data) (b : Bool) {k m : Nat} (l : k<m) :
    arrival d b k<arrival d b m := by
  have e := monotone d b l
  unfold arrival;omega

theorem consecutive (d : Data) (g : Good d) (b : Bool) (k : Nat) :
    let f := trace ((encodeInput d).row [b,true])
    let u := arrival d b k
    let v := arrival d b (k+1)
    complete f u ∧ complete f v ∧
      (∀ t,u<t → t<v → ¬complete f t) ∧
      v=u+6566*(if swap b k then turns d-d.w.length else turns d+d.w.length) := by
  refine ⟨(events _ g _ _).mpr ⟨k,rfl⟩,(events _ g _ _).mpr ⟨k+1,rfl⟩,?_,?_⟩
  · intro t a z e
    obtain ⟨j,rfl⟩ := (events _ g _ _).mp e
    by_cases l : j<k
    · have e := orderTime d b l;omega
    by_cases r : k+1<j
    · have e := orderTime d b r;omega
    have e : j=k ∨ j=k+1 := by omega
    rcases e with rfl|rfl <;> omega
  rw [arrival,arrival,interval]
  omega

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Serial.Alternate.Beacon
