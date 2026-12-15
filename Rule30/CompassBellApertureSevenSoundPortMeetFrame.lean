import Rule30.CompassBellApertureSevenSoundPortMeetAlarm
import Rule30.CompassBellApertureSevenSoundPortSpoolControl

/-! Four physical command phases. The two counts can be recovered
without a timestamp from the first changed reads in opposite
directions. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meet
open Watched.Control.Seven.Edge Packet
open Sound.Port (West)
open Stride (lane lowerMany)
open Spool (Q)

def delay : Q → Nat
  | .a => 0
  | .b => 1
  | .c => 2
  | .d => 3

def phase (q : Q) := (11+delay q)%13
def width : Q → Nat
  | .a | .c => 16
  | .b | .d => 15

def upper : Q → Nat
  | .a => 0xaf16
  | .b => 0x21b3
  | .c => 0xb29c
  | .d => 0x1ee6
def usual : Q → Nat
  | .a => 0x2f16
  | .b => 0x61b3
  | .c => 0x329c
  | .d => 0x5ee6

def atTime (j : Nat) (q : Q) := date j+delay q
def westSite (q : Q) (k : Nat) : Int := 7+↑(delay q)-1677*↑k
def eastSite (q : Q) (k : Nat) : Int := lane k+↑(width q)
def changed (x : Row) (q : Q) (i : Int) := x i != Compare.base (i-41*↑(phase q))
def firstAt (f : Nat → Int) (x : Row) (q : Q) (k : Nat) :=
  (∀u<k,changed x q (f u)=false) ∧ changed x q (f k)=true

theorem firstAt.unique {f : Nat → Int} {x : Row} {q : Q} {k i : Nat}
    (h : firstAt f x q k) (g : firstAt f x q i) : k=i := by
  have a : ¬i<k := fun l=>Bool.false_ne_true ((h.1 i l).symm.trans g.2)
  have b : ¬k<i := fun l=>Bool.false_ne_true ((g.1 k l).symm.trans h.2)
  omega

variable {x : Row} {q : Q} {b : Int} {m n j k : Nat}

theorem limits (q : Q) : delay q≤3 ∧ 15≤width q ∧ width q≤16 :=
  by cases q <;> decide

theorem timePhase (j : Nat) (q : Q) : atTime j q%13=phase q := by
  unfold atTime date phase;omega

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3500000 in
private theorem payload (a : Approach x b (64+delay q)) : Has x (b+1) (width q) (upper q) := by
  obtain ⟨y,h,rfl⟩ := a
  rw [show b+1=b+41-41+1 by omega]
  exact Prime.sample h (by cases q <;> decide) (by cases q <;> decide +kernel)

private theorem reference (j k : Nat) (q : Q) :
    Has (run Compare.base (atTime j q)) (lane k+1) (width q) (usual q) := by
  have r : ∀q : Q,∀i : Fin (width q),
      (usual q).testBit i.val=ground (phase q+12) (40-i.val) := by
    intro i;cases i <;> decide +kernel
  have e : ∀i,ground (atTime j q+12) i=ground (phase q+12) i := by
    intro i
    have a := timePhase j q
    simp only [ground,field,show (atTime j q+12)%13=(phase q+12)%13 by omega]
  apply standard _ _ (by have := limits q;omega)
  simp only [e]
  exact r q

theorem right (l : j≤n) (q : Q) :
    let t := atTime j q
    let i := eastSite q (n-j)
    West (run (east n) t) (run Compare.base t) (i-1) ∧
    run (east n) t i≠run Compare.base t i := by
  have v := limits q
  have p := incoming l (64+delay q)
  rw [show 129+1677*j+(64+delay q)=atTime j q by unfold atTime date;omega] at p
  have a := payload p
  have b := reference j (n-j) q
  have u : Has (run Compare.base (atTime j q)) (lane (n-j)+1) (width q-1) (upper q) :=
    b.replace (by omega) (by cases q <;> decide +kernel)
  have r := ordinary (p.lower (p:=atTime j q) (by omega)
    (by unfold atTime date;omega)) (a.replace (by omega) (by cases q <;> decide +kernel)) u rfl
  dsimp only [eastSite]
  refine ⟨r.trim (by omega),?_⟩
  rw [show lane (n-j)+↑(width q)=lane (n-j)+1+↑(width q-1:Nat) by omega,
    ←a _ (by omega),←b _ (by omega)]
  cases q <;> decide +kernel

theorem left (l : j≤m) (n : Nat) (q : Q) :
    Rightmost (run (row m n) (atTime j q)) (run (east n) (atTime j q))
      (westSite q (m-j)) := by
  rw [show westSite q (m-j)=pin m+↑(atTime j q) by unfold westSite pin atTime date;omega]
  exact flight m n _

theorem findWest (l : j≤m) (h : j≤n) (q : Q) :
    firstAt (westSite q) (run (row m n) (atTime j q)) q (m-j) := by
  have v := limits q
  have f := left l n q
  have e := (right h q).1
  have z (k : Nat) : run (east n) (atTime j q) (westSite q k)=
      Compare.base (westSite q k-41*↑(phase q)) := by
    rw [e _ (by unfold westSite eastSite lane;omega),aligned,timePhase]
  constructor
  · intro u hu
    rw [changed,f.2 _ (by unfold westSite;omega),z]
    simp
  rw [changed,←z]
  simpa using f.1

theorem findEast (l : j≤m) (h : j≤n) (q : Q) :
    firstAt (eastSite q) (run (row m n) (atTime j q)) q (n-j) := by
  have v := limits q
  have f := left l n q
  obtain ⟨e,u⟩ := right h q
  have z (k : Nat) : run (row m n) (atTime j q) (eastSite q k)=
      run (east n) (atTime j q) (eastSite q k) :=
    f.2 _ (by unfold westSite eastSite lane;omega)
  constructor
  · intro r hr
    rw [changed,z,e _ (by unfold eastSite lane;omega),aligned,timePhase]
    simp
  rw [changed,z,←timePhase j q,←aligned]
  simpa using u

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meet
