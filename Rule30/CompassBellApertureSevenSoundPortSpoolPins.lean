import Rule30.CompassBellApertureSevenSoundPortSpoolTransit

/-! Two phase bits, one head bit, and a literal pair for every write.
All local decisions use the same sites each time. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Spool
open Stride (lane rail)
open Packet

def mode (x : Row) (b : Int) :=
  if x (b-1) then (if x (b-2) then Q.d else Q.c)
  else (if x (b-2) then Q.b else Q.a)

def head (x : Row) (b : Int) := x (b+6)
def side (x : Row) (b : Int) := x (b+5)
def empty (x : Row) (b : Int) := mode x b == .a && !x (b+7)
def pair (x : Row) (b : Int) := head x b && !side x b
def output (x : Row) (b : Int) :=
  if !empty x b && pair x b then [head x b,side x b] else []

def marker (x : Row) (b : Int) :=
  match mode x b with
  | .a => !head x b || !x (b+7)
  | .b => head x b
  | .c => !head x b || !side x b
  | .d => head x b

def lockBit (x : Row) (b : Int) :=
  match mode x b with
  | .a | .c => !head x b
  | .b => !side x b
  | .d => x (b+4)

def move (x : Row) (b : Int) :=
  if mode x b == .d && !head x b then b+533 else b

def ticks (x : Row) (b : Int) : Nat :=
  match mode x b with
  | .a => 5
  | .b | .c => 6
  | .d => if head x b then 9 else 1660

def plain : Q → Nat
  | .a => 0x6e6
  | .b => 0x19c
  | .c => 0x1b3
  | .d => 0x708

def close : Q → Nat
  | .a => 0x5a6
  | .b => 0x77c
  | .c => 0x523
  | .d => 0x564

def top (q : Q) (f a : Bool) :=
  (f && !a) || (if q==.a || q==.c then !a else a)
def low (q : Q) (f a : Bool) :=
  (q==.b && !a) || (q==.c && (!f || a))

structure Pins (x : Row) (b : Int) (q : Q) (f a : Bool) : Prop where
  m : mode x b=q
  h : head x b=top q f a
  u : side x b=low q f a
  e : empty x b=(f && !a && q==.a)
  r : marker x b=f
  l : f=true → lockBit x b=a

abbrev checks (z : Nat) (q : Q) (f a : Bool) :=
  let h := z.testBit 5
  let u := z.testBit 4
  h=top q f a ∧ u=low q f a ∧
  (q==.a && !z.testBit 6)=(f && !a && q==.a) ∧
  (match q with
    | .a => !h || !z.testBit 6
    | .b => h
    | .c => !h || !u
    | .d => h)=f ∧
  (f=true → (match q with
    | .a | .c => !h
    | .b => !u
    | .d => z.testBit 3)=a)

variable {x : Row} {b : Int} {i k n : Nat} {q : Q} {a f : Bool}

theorem fromBits {z : Nat} (w : Lower x b (tone q)) (v : Has x (b+1) 11 z)
    (u : checks z q f a) : Pins x b q f a := by
  have r : mode x b=q := by
    rw [mode,show b-1=b-↑(1:Nat) by omega,show b-2=b-↑(2:Nat) by omega,w,w]
    cases q <;> rfl
  have e (j : Nat) (l : j<11) : x (b+(↑j+1))=z.testBit j := by
    rw [show b+(↑j+1)=b+1+↑j by omega,←v j l]
  rcases u with ⟨d,g,h,p,t⟩
  refine ⟨r,?_,?_,?_,?_,?_⟩
  all_goals
    simp only [head,side,marker,lockBit,empty,r,
      show x (b+4)=z.testBit 3 from e 3 (by decide),
      show x (b+5)=z.testBit 4 from e 4 (by decide),
      show x (b+6)=z.testBit 5 from e 5 (by decide),
      show x (b+7)=z.testBit 6 from e 6 (by decide)]
    assumption

theorem plainBits (h : Lower x (b+lane (n+1)) (tone q)) :
    Has x (b+1) 11 (plain q) := by
  have u := Stride.lowerMany h (13*n+12)
  rw [show b+lane (n+1)-41*↑(13*n+12:Nat)=b+41 by unfold lane;omega] at u
  have e : Lower x (b+41) (tone q+12) := u.phase (by omega)
  have c : ∀ j : Fin 11,
      (plain q).testBit j.val=ground (tone q+12) (40-j.val) := by cases q <;> decide +kernel
  intro j l
  rw [show b+1+↑j=b+41-↑(40-j:Nat) by omega,e]
  exact c ⟨j,l⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3500000 in
theorem Inbound.bits (h : Inbound x b q) : Has x (b+1) 11 (close q) := by
  obtain ⟨y,s,rfl⟩ := h
  rw [show b+1=b+41-41+1 by omega]
  exact Prime.sample s (by cases q <;> decide) (by cases q <;> decide +kernel)

theorem End.pins (h : End x b q a) : Pins x b q true a := by
  cases a
  · exact fromBits (Inbound.lower h) (Inbound.bits h) (by cases q <;> decide +kernel)
  obtain ⟨⟨u,z,g,w⟩,p⟩ := (show Seal _ _ _ from h)
  have t : ∀y∈safe (tone q%13),
      (q=.a → y.testBit 5=false ∧ y.testBit 6=true) → checks y q true true :=
    by cases q <;> decide +kernel
  apply fromBits u w (t z g _)
  intro e
  rw [w 5 (by decide),w 6 (by decide),show b+1+↑(5:Nat)=b+6 by omega,
    show b+1+↑(6:Nat)=b+7 by omega]
  exact p e

theorem Frame.before (h : Frame x q i k a) {j : Nat} (l : j<rail k a) :
    Lower x (lane i+lane j) (tone q) ∧ Has x (lane i+lane j+1) 11 (plain q) := by
  have e := h.tip.lower
  let d := rail k a-j-1
  rw [show lane i+lane (rail k a)=lane i+lane j+lane (d+1) by unfold d lane;omega] at e
  exact ⟨Stride.behind e,plainBits e⟩

theorem Frame.initial (h : Frame x q i (k+1) a) :
    Pins x (lane i) q false false := by
  obtain ⟨d,e⟩ := h.before (j:=0) (by cases a <;> simp [rail])
  rw [show lane i+lane 0=lane i by simp [lane]] at d e
  exact fromBits d e (by cases q <;> decide +kernel)

theorem Frame.last (h : Frame x q i 0 a) : Pins x (lane i) q true a := by
  have e := h.tip.pins
  rw [show lane i+lane (rail 0 a)=lane i by cases a <;> simp [lane,rail]] at e
  exact e

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Spool
