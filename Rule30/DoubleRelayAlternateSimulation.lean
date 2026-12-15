import Rule30.DoubleRelayAlternateGap

/-!
The same simulation accepts every ordinary return, a selector
reversal, and a terminal edit turning a last 1 into a last 0.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Serial.Alternate

def finalZero (d : Data) : CTS.Config (tag d) :=
  ⟨⟨span d+2,by change span d+2<turns d;unfold turns;omega⟩,[false]⟩

def Live (d : Data) (c : CTS.Config (tag d)) (x : Row) :=
  (∃ (k n : Nat) (b : Bool), c=here d b n ∧ Gate d (k*turns d+n) x (result d b n)) ∨
  (c=finalZero d ∧ ∃ k, Gate d (boundary d k) x 1) ∨
  (CTS.halted c ∧ ∃ i, Gate d i x 0)

variable {d : Data} {x : Row} {c : CTS.Config (tag d)}

theorem Live.finish (h : Live d c x) (v : CTS.halted c) : emptyAlarm.eventually x := by
  rcases h with ⟨k,n,b,rfl,_⟩|⟨rfl,_⟩|⟨_,i,e⟩
  · exact absurd v (live d b n)
  · exact absurd v (by unfold CTS.halted finalZero;simp)
  exact ⟨455,e.seen.read.mpr rfl⟩

theorem Live.next (g : Good d) (h : Live d c x) (v : ¬CTS.halted c) :
    ∃ t, 0<t ∧ Live d (CTS.next c) (run x t) ∧
      ∀ j<t, ¬emptyAlarm.fires (run x j) := by
  rcases h with ⟨k,n,b,rfl,e⟩|⟨rfl,k,e⟩|⟨u,_⟩
  · have z := e.next
    rw [step,again,←step,(advance d g b n).1] at z
    exact ⟨6566,by decide,.inl ⟨k,n+1,b,ordinary d g b n,z⟩,e.quiet (alive _ _ _).1⟩
  · have z := e.next
    rw [release] at z
    exact ⟨6566,by decide,.inr (.inr ⟨rfl,_,z⟩),e.quiet (by decide)⟩
  exact absurd u v

def sim (d : Data) (g : Good d) : Simulation (@CTS.next (tag d)) CTS.halted emptyAlarm where
  Rel := Live d
  finish := Live.finish
  advance := Live.next g

theorem start (g : Good d) {k : Nat} {b : Bool} (e : Gate d (k*turns d) x (pending b)) :
    (sim d g).Rel (CTS.initial (tag d) [b,true]) x := by
  apply Or.inl
  exact ⟨k,0,b,(initial _ _).2.symm,by rw [(initial _ _).1];exact e⟩

theorem both (d : Data) (g : Good d) (b : Bool) (k : Nat) :
    let z := swap b k
    let x := fresh d b k
    (sim d g).Rel (CTS.initial (tag d) [z,true]) x ∧
    (sim d g).Rel (CTS.initial (tag d) [!z,true]) (flip x) :=
  ⟨start g (generated d g b k),start g (generated d g b k).switch⟩

theorem finalChange (d : Data) (g : Good d) (b : Bool) (k : Nat) (l : swap b k=true) :
    (sim d g).Rel (finalZero d) (flip (endRow d b k)) ∧
      Halts CTS.next CTS.halted (finalZero d) ∧
      emptyAlarm.eventually (flip (endRow d b k)) := by
  have e : (sim d g).Rel (finalZero d) (flip (endRow d b k)) :=
    Or.inr (.inl ⟨rfl,k,(terminal d g b k l).1.switch⟩)
  have h : Halts CTS.next CTS.halted (finalZero d) := ⟨1,rfl⟩
  exact ⟨e,h,((sim d g).correct e).mp h⟩

theorem correct (d : Data) (g : Good d) (b : Bool) :
    Halts CTS.next CTS.halted (CTS.initial (tag d) [b,true]) ↔
      emptyAlarm.eventually ((encoder d).row [b,true]) := by
  have h := Flow.loaded (step d) b
  rw [←Nat.zero_mul (turns d)] at h
  rw [built,(sim d g).correct (start g h)]
  constructor
  · rintro ⟨n,v⟩
    exact ⟨663+n,by rwa [run_add]⟩
  rintro ⟨n,v⟩
  exact absurd v (quiet d g b n)

theorem runs (d : Data) (g : Good d) (b : Bool) :
    ¬Halts CTS.next CTS.halted (CTS.initial (tag d) [b,true]) := by
  rw [correct d g,built]
  exact fun ⟨t,h⟩ => quiet d g b t h

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Serial.Alternate
