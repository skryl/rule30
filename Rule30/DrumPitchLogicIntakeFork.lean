import Rule30.DrumPitchLogicIntakeRelayAffine

/-! A phase-dependent affine return. Each candidate slot has two
possible histories selected by a single bit a. The control commands
are identical for both histories. A high input emits at k = 5 if
the physical rear phase is high and at k = 8 otherwise. A low
input emits nothing. The rear always changes by XOR. -/
namespace Rule30.DrumPitch.Carry.Duplex.Socket.Logic.Intake.Fork
open DrumMirror.Rail (Held)
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 10000000

abbrev Mode := Fin 5
def turn (m : Mode) : Mode := [1,2,3,4,1][m.val]!
def pair (m : Mode) (a : Bool) : Data := [[2,3],[1,2],[3,1],[0,3],[2,0]][m.val]![a.toNat]!
def card : Radix.Card := ⟨3,true,2⟩
def digit (q : Bool) := if q then 5 else 8
def branch (m : Mode) (w : Bool) := digit (rear (pair m w))
def active (m : Mode) (w : Bool) := front (pair m w)

def paths : List Ops :=
[
  [0,1,2,2,2,2,1,2,2,2,2,2,1,2,2,2,2,2,1,2,2,2,2,2,1,2,2,2,2,2,1,10,4,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,6,4,2,8,6],
  [0,1,2,2,1,1,2,2,2,2,2,1,2,2,2,2,2,1,2,2,2,2,2,1,2,2,2,2,2,1,2,2,2,2,2,1,2,2,2,2,2,1,2,2,2,2,2,1,7,4,4,2,2,8],
  [0,1,2,2,2,1,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,6,4,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,5,7],
  [0,1,2,2,2,1,2,2,2,2,2,1,2,2,2,2,2,1,2,2,2,2,2,1,2,2,2,2,2,1,7,4,4,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2],
  [0,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,6,4,2,8,6]]

def serve (m : Mode) := paths[m.val]!

theorem facts : ∀m a,
    rear (pair (turn m) a)=xor (rear (pair m a)) (front (pair m a)) ∧
    (∀w,active m w=true → Radix.output card (pair m a) (branch m w)=(a==w)) := by decide

theorem slots : ∀u,∀k : Fin 9,
    Radix.output card u k.val=(front u && (k.val==digit (rear u))) ∧
    Radix.flag card u k.val=false := by decide

theorem length : ∀m,(serve m).length=54 := by decide +kernel

def valid (u : Data) (goal : Label) : Nat → Ops → Label → Bool
  | _,[],s => decide (s=goal)
  | i,q::qs,s =>
    let b := link q s
    b.ok && (b.pin==((i==0) && front u)) && Radix.sample card u i b.lamp &&
      valid u goal (i+1) qs b.next

theorem verified : ∀m a,
    valid (pair m a) (fullState (pair (turn m) a)) 0 (serve m) (entryState (pair m a))=true ∧
    codes (serve m)=Socket.seq (beginAt (pair m a))++codes ((serve m).drop 1) := by decide +kernel

variable {x : Row} {ys : List Nat} {u : Data} {m : Mode} {a : Bool}

theorem runOps {s t : Label} {qs : Ops} {k : Nat}
    (h : Held x (codes qs++ys) 20 (word s)) (v : valid u t k qs s=true) :
    Held (stepBy x qs.length) ys 20 (word t) ∧
      ∀i,i<qs.length → Penta.Tern.pin (film x) i=(((k+i)==0) && front u) ∧
        Radix.sample card u (k+i) (Penta.Tern.lamp (film x) i)=true := by
  induction qs generalizing x k s with
  | nil =>
    rw [valid,decide_eq_true_eq] at v
    subst s
    rw [List.length_nil,stepBy_zero]
    exact ⟨h,fun i hi => False.elim (by omega)⟩
  | cons q qs ih =>
    rw [valid,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at v
    rw [codes,List.append_assoc] at h
    obtain ⟨z,r,w⟩ := arc h v.1.1.1
    have e := ih z v.2
    rw [List.length_cons,show qs.length+1=1+qs.length by omega,stepBy_add]
    refine ⟨e.1,?_⟩
    intro i l
    cases i with
    | zero =>
      rw [Penta.Tern.pin,zero,r,Nat.add_zero,←atLamp,zero,w]
      exact ⟨beq_iff_eq.mp v.1.1.2,v.1.2⟩
    | succ i =>
      have d := e.2 i (by omega)
      rw [place,Penta.Tern.pin,←compose,←atLamp,←compose,show k+1+i=k+(i+1) by omega] at d
      rw [Penta.Tern.pin,←atLamp,show i+1=1+i by omega,show k+(1+i)=k+(i+1) by omega]
      exact d

def Display (y : Row) (u : Data) :=
  y (-1)=front u ∧ y 2=rear u ∧ (∀i,0<i → i<54 → Penta.Tern.pin y i=false) ∧
    ∀k,k<9 → Penta.Tern.lamp y (6*k+2)=Radix.output card u k ∧
      Penta.Tern.lamp y (6*k+3)=false

theorem runSlot (h : Held x (codes (serve m)++ys) 20 (word (entryState (pair m a)))) :
    Held (stepBy x 54) ys 20 (word (fullState (pair (turn m) a))) ∧ Display (film x) (pair m a) := by
  have z := runOps h (verified m a).1
  rw [length] at z
  rw [(verified m a).2,List.append_assoc,(Logic.packet _).1] at h
  have p := Door.pins (openGate (u:=pair m a) h).1
  refine ⟨z.1,p.1,p.2,?_,?_⟩
  · intro i hi r
    have f := (z.2 i r).1
    simpa [show (i==0)=false from beq_eq_false_iff_ne.mpr (by omega)] using f
  intro k l
  have b := (z.2 (6*k+2) (by omega)).2
  have c := (z.2 (6*k+3) (by omega)).2
  simp [Radix.sample,show (6*k+2)/6=k by omega,show (6*k+3)/6=k by omega] at b c
  exact ⟨b,c.trans (slots _ ⟨k,l⟩).2⟩

end Rule30.DrumPitch.Carry.Duplex.Socket.Logic.Intake.Fork
