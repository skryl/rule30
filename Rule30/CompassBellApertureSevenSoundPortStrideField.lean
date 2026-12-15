import Rule30.CompassBellApertureSevenSoundPortStrideTransit

/-! The first non-ordinary station. All probes are literal bits. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Stride
open Packet

def plain (p : Bool) : Nat := if p then 0x19c else 0x238
def close (p : Bool) : Nat := if p then 0x59c else 0x466

variable {x : Row} {b : Int} {p a : Bool} {k n t : Nat}

theorem lowerMany (h : Lower x b t) (n : Nat) : Lower x (b-41*↑n) (t+n) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [show b-41*↑(n+1:Nat)=b-41*↑n-41 by omega]
    exact ih.west

theorem behind (h : Lower x (b+lane n) t) : Lower x b t := by
  have f := lowerMany h (13*n)
  rw [show b+lane n-41*↑(13*n:Nat)=b by unfold lane;omega] at f
  exact f.phase (by omega)

theorem plainBehind (h : Lower x (b+lane (n+1)) (phase p)) :
    Has x (b+1) 11 (plain p) := by
  have f := lowerMany h (13*n+12)
  rw [show b+lane (n+1)-41*↑(13*n+12:Nat)=b+41 by unfold lane;omega] at f
  have q : Lower x (b+41) (phase p+12) := f.phase (by omega)
  have c : ∀ r : Bool,∀ i : Fin 11,
      (plain r).testBit i.val=ground (phase r+12) (40-i.val) := by decide +kernel
  intro i hi
  rw [show b+1+↑i=b+41-↑(40-i:Nat) by omega,q]
  exact c p ⟨i,hi⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3500000 in
theorem Inbound.closeAt (h : Inbound x b p) : Has x (b+1) 11 (close p) := by
  obtain ⟨y,s,rfl⟩ := h
  rw [show b+1=b+41-41+1 by omega]
  exact Prime.sample s (by cases p <;> decide) (by cases p <;> decide +kernel)

/-- p is phase, f marks a boundary, a distinguishes the locked
boundary from an arriving packet. Ordinary sites use f=a=false. -/
structure Pins (x : Row) (b : Int) (p f a : Bool) : Prop where
  o : odd x b=p
  s : stop x b=f
  r : stay x b=(f && (a || !p))
  e : empty x b=(f && !a && !p)
  h : head x b=(!p || a)
  u : x (b+5)=(if p then !a else !f || a)

abbrev checks (z : Nat) (p f a : Bool) :=
  let v := !(z.testBit 3) || z.testBit 1
  let j := z.testBit 6 || z.testBit 7
  (if p then !(z.testBit 4) || z.testBit 10 else v || j)=f ∧
  (if p then !(z.testBit 4) else j)=(f && (a || !p)) ∧
  (!p && v)=(f && !a && !p) ∧
  z.testBit 5=(!p || a) ∧
  z.testBit 4=(if p then !a else !f || a)

theorem pinsAt {f : Bool} {z : Nat} (w : Lower x b (phase p)) (h : Has x (b+1) 11 z)
    (l : checks z p f a) : Pins x b p f a := by
  have q : odd x b=p := by
    rw [odd,show b-2=b-↑(2:Nat) by omega,w]
    cases p <;> decide
  have r (i : Nat) (hi : i<11) : x (b+↑(i+1:Nat))=z.testBit i :=
    by rw [show b+↑(i+1:Nat)=b+1+↑i by omega,←h i hi]
  have s : ∀i : Nat,i<11 → x (b+(↑i+1))=z.testBit i := r
  refine ⟨q,?_,?_,?_,?_,?_⟩
  all_goals
    simp only [stop,stay,empty,head,vacant,localPair,q,
      show x (b+2)=z.testBit 1 from s 1 (by decide),
      show x (b+4)=z.testBit 3 from s 3 (by decide),
      show x (b+5)=z.testBit 4 from s 4 (by decide),
      show x (b+6)=z.testBit 5 from s 5 (by decide),
      show x (b+7)=z.testBit 6 from s 6 (by decide),
      show x (b+8)=z.testBit 7 from s 7 (by decide),
      show x (b+11)=z.testBit 10 from s 10 (by decide)]
  all_goals
    rcases l with ⟨l₁,l₂,l₃,l₄,l₅⟩
    assumption

theorem End.pins (h : End x b p a) : Pins x b p true a := by
  cases a with
  | false =>
    exact pinsAt (Inbound.wall h) (Inbound.closeAt h) (by cases p <;> decide +kernel)
  | true =>
    obtain ⟨w,z,g,u⟩ := (show Locked _ _ _ from h)
    have c : ∀ r : Bool,∀ y∈safe (phase r%13),checks y r true true := by decide +kernel
    exact pinsAt w u (c _ _ g)

theorem Frame.before (h : Frame x b p k a) {i : Nat} (l : i<rail k a) :
    Pins x (b+lane i) p false false := by
  have e := h.endpt.wall
  let d := rail k a-i-1
  rw [show b+lane (rail k a)=b+lane i+lane (d+1) by unfold d lane;omega] at e
  exact pinsAt (behind e) (plainBehind e) (by cases p <;> decide +kernel)

theorem Frame.center (h : Frame x b p 0 a) : Pins x b p true a := by
  have e := h.endpt.pins
  rw [show b+lane (rail 0 a)=b by cases a <;> simp [rail,lane]] at e
  exact e

theorem Frame.lead (h : Frame x b p (k+1) a) : Pins x b p false false := by
  have e := h.before (i:=0) (by cases a <;> simp [rail])
  simpa only [lane,Int.natCast_zero,Int.mul_zero,Int.add_zero] using e

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Stride
