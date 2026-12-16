import Rule30.DoubleRelayBobbinTrackPulsePortSource
import Rule30.DoubleRelayBobbinTrackPulsePortPredict

/-! The ordinary orbit takes two autonomous branch-dependent returns.
One may separately replace the generated bit at either data date. -/
namespace Rule30.DoubleRelay.Bobbin.Track.PulsePort
open ForwardLoom.B75.Pulse Packet
set_option Elab.async false

def wait (b : Bool) : Nat := if b then 1 else 2
def delay (b : Bool) := 8*wait b+8

/-- Number of skipped opportunities after the second gate. -/
def skip (a b c : Bool) : Nat :=
  if b then
    if a then 1 else if c then 2 else 1
  else if a then
    if c then 7 else 0
  else if c then 4 else 1

def gap (a b c : Bool) := 8*skip a b c+8
def result (a b c : Bool) := a || !b || c
def resume (x : Row) (b c : Bool) := set (run (trial x b) (delay b)) c
def saved (a b c : Bool) := swap (roll 3 (payload a b) (delay b)) c

variable {a : Bool} {x : Row}

theorem Seed.second (s : Seed x a) (b : Bool) :
    Arrival (trial x b) (delay b) (!b) := by
  obtain ⟨g,w⟩ := s.after b
  exact verified (m:=wait b) g w (by cases b <;> decide)
    ((by decide +kernel : ∀i j : Bool,check (payload i j) (wait j) (!j)=true) a b)

theorem Seed.resume (s : Seed x a) (b c : Bool) :
    gate (PulsePort.resume x b c) c ∧
      Has (PulsePort.resume x b c) 1 (90-delay b) (saved a b c) := by
  obtain ⟨g,w⟩ := s.after b
  exact ⟨(s.second b).signal.replace c,
    switch (active w g.time (delay b) (by cases b <;> decide)) c⟩

set_option maxHeartbeats 3000000 in
theorem Seed.third (s : Seed x a) (b c : Bool) :
    Arrival (PulsePort.resume x b c) (gap a b c) (result a b c) := by
  obtain ⟨g,w⟩ := s.resume b c
  exact verified (m:=skip a b c) g w
    ((by decide +kernel : ∀i j k : Bool,8*skip i j k+10≤90-delay j) a b c)
    ((by decide +kernel : ∀i j k : Bool,
      check (saved i j k) (skip i j k) (result i j k)=true) a b c)

theorem ordinary (s : Seed x a) :
    mark x ∧ gate (run x 3) a ∧
    Arrival (run x 3) (delay a) (!a) ∧
    Arrival (run x (3+delay a)) (if a then 16 else 40) true := by
  have f := s.second a
  have z := s.third a (!a)
  unfold resume at z
  rw [f.signal.same,s.normal,←run_add,
    show gap a a (!a)=(if a then 16 else 40) by cases a <;> rfl,
    show result a a (!a)=true by cases a <;> rfl] at z
  rw [s.normal] at f
  exact ⟨s.mark,s.data,f,z⟩

theorem influence (s : Seed x a) :
    Arrival (trial x true) 16 false ∧ Arrival (trial x false) 24 true := by
  exact ⟨s.second true,s.second false⟩

theorem repeatLow (s : Seed x false) :
    Arrival (resume x false true) 40 true ∧
    Arrival (resume x false false) 16 true := by
  exact ⟨s.third false true,s.third false false⟩

end Rule30.DoubleRelay.Bobbin.Track.PulsePort
