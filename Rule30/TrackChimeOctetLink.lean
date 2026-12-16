import Rule30.TrackChimeOctetRoute

/-! One-row interface. The running receiver and the external
eight-rule observer are both proved on the same initial row. Their
unconditional agreement is the missing communication theorem. -/
namespace Rule30.TrackChime.Octet
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin.Track hiding frame
open DoubleRelay.Bobbin
open TagRelay.Apex.Beacon.Long (test count)
set_option Elab.async false
set_option maxHeartbeats 1200000

variable {P w : Word} {n k : Nat} {H : Prop}

def supplies (a : Cycle.Board P w) (lag : Nat) :=
  ∀i j,j<2 → asked a.x (2*i+j) →
    (bit a.x (2*i+j)=true ↔ a.slowReceived lag (Trio.date 0 i))

theorem supplied (a : Cycle.Board P w) (h : Latch.Emitter P w H) (g : Armed a.x)
    (e : supplies a k) :
    ∃z,agrees a.x z ∧ Trio.trace z 0=a.slowReceived k := by
  classical
  let z (i : Nat) := decide (a.slowReceived k (Trio.date 0 i))
  have s : repeated a.x z := by
    constructor
    · intro n l
      apply decide_eq_false
      rintro ⟨i,_,v⟩
      obtain ⟨m,f⟩ := a.evenGrid h k i
      unfold Trio.date at f v
      omega
    intro i j l r
    exact Bool.eq_iff_iff.mpr ((e i j l r).trans decide_eq_true_iff.symm)
  refine ⟨z,enough g s,?_⟩
  funext t
  apply propext
  constructor
  · rintro ⟨i,v,rfl⟩
    exact of_decide_eq_true v
  rintro ⟨i,v,rfl⟩
  obtain ⟨m,p⟩ := a.evenGrid h k i
  exact ⟨2*m,decide_eq_true ⟨i,v,p.symm⟩,p⟩

theorem conditional (a : Cycle.Board P w) (h : Latch.Emitter P w H) (g : Armed a.x)
    (e : supplies a k) (dense : Bool) :
    ((∃t,test count dense a.x t) ↔ H) ∧
    ((∃j,∀m,j≤m → test count dense a.x (4194304*m+16671)) ↔ H) := by
  obtain ⟨z,s,r⟩ := supplied a h g e
  rw [alarm g s,forever g s,r,a.slowDetect h]
  exact ⟨Iff.rfl,Iff.rfl⟩

def script (q : Fin n → Two.Instr (Fin n)) (s : Two.Config (Fin n)) :=
  board Latch.Script.P (Latch.Script.word q s)

/-- Both unconditional readings. They need not coincide. -/
theorem sameRow (q : Fin n → Two.Instr (Fin n)) (s : Two.Config (Fin n))
    (lag : Nat) (dense : Bool) :
    let a := script q s
    (Trio.locked (a.slowReceived lag) ↔ Halts (Two.step q) (Two.stopped q) s) ∧
    ((∃t,test count dense a.x t) ↔ Trio.locked (Trio.trace (observed a.x) 0)) :=
  ⟨(script q s).slowDetect (Latch.Script.correct q s) lag,actualAlarm (liveBoard _ _) _⟩

theorem scriptAlarm (q : Fin n → Two.Instr (Fin n)) (s : Two.Config (Fin n))
    (e : supplies (script q s) k) (dense : Bool) :
    (∃t,test count dense (script q s).x t) ↔ Halts (Two.step q) (Two.stopped q) s :=
  (conditional (script q s) (Latch.Script.correct q s) (liveBoard _ _) e dense).1

end Rule30.TrackChime.Octet
