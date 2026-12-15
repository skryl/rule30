import Rule30.CompassBellCrestTempoFieldCarryPhaseHead

/-! One changed glyph bit reverses the selector and timing of
every later job. The eventual oscillator break reverses as well,
including through an intervention at the terminal probe itself. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Phase
open Pulse (Word)

def operand (v : Word) := v.head?.getD true
def contact (x : Row) (j : Int) (q a b : Bool) :=
  x j=a ∧ Contacts (run x 1100) (j-1100) a b ∧
  sense (run x (1100+delay a)) j=(q,a,b)

theorem seen {x : Row} {n : Nat} {v : List Card} {q a b : Bool}
    (h : Ready x n (job q b::v) a) :
    contact x (slot n (job q b::v)) q a (job q b).fresh := by
  have z := installed h
  have r := StageAt.read (q:=q) (b:=b) z.stage false
  rw [alter,Duo.mark,if_neg (by decide),Bool.xor_false,Int.sub_add_cancel] at r
  exact ⟨z.1,z.contacts,by rw [run_add];exact r⟩

theorem seenLater {x : Row} {n : Nat} {v : Word} {a : Bool}
    (h : Ready x n (remaining v) a) :
    contact x (slot n (remaining v)) v.isEmpty a (operand v) := by
  cases v with
  | nil => exact seen (q:=true) (b:=true) (v:=[]) h
  | cons b v => exact seen (q:=false) (b:=b) (v:=remaining v) h

theorem copied (u v : Word) (b e : Bool) :
    ((parity u^^e)^^b^^parity v)=(parity (u++b::v)^^e) := by
  rw [parityAppend,parity]
  cases parity u <;> cases parity v <;> cases e <;> cases b <;> decide

theorem downstream (u p r : Word) (b e : Bool) :
    let w := u++b::(p++r)
    let i := stamp w (command w u)
    let x := follow (seed w) i (spot w u) (parity u) e
    let z := run x (1668*p.length)
    let g := u++b::p
    contact z (spot w g) r.isEmpty (parity g^^e) (operand r) := by
  have h := ((dataTouch u (p++r) b).response e).2
  have y : remaining (p++r)=cards p++remaining r := by simp [remaining,cards]
  change Ready _ _ _ ((toggle b).output _) at h
  rw [y,xor] at h
  have d := h.prefix (cards p)
  rw [fold,copied,time,cards,List.length_map] at d
  have length : deck (u++b::(p++r))=leading (u++b::(p++r)) (u++b::p)++remaining r := by
    simp [leading,deck,remaining,cards]
  dsimp only
  rw [distance _ _ _ length]
  exact seenLater d

theorem swap (a : Bool) : delay a≠delay (a^^true) ∧ delay a+delay (a^^true)=4 := by
  cases a <;> decide

theorem dataClock (u v : Word) (b e : Bool) :
    let w := u++b::v
    FieldBeat.clock (logAt (seed w) (stamp w (command w u)) (spot w u) e)
      (deadline w) (parity w^^e) := by
  have h := (dataTouch u v b).clock e
  change FieldBeat.clock _ _ (eval (remaining v) ((toggle b).output _)) at h
  rw [left,xor,copied] at h
  exact h

theorem probeClock (w : Word) (e : Bool) :
    FieldBeat.clock (logAt (seed w) (stamp w (probe w)) (spot w w) e)
      (deadline w) (parity w^^e) := by
  have h := (lastTouch w).clock e
  change FieldBeat.clock _ _ (eval [] (last.output _)) at h
  rw [eval,test] at h
  exact h

theorem dataBreaks (u v : Word) (b e : Bool) (i : Nat) :
    let w := u++b::v
    FieldBeat.breaks (logAt (seed w) (stamp w (command w u)) (spot w u) e) i ↔
      (parity w^^e)=true ∧ i=deadline w := (dataClock u v b e).time i

theorem probeBreaks (w : Word) (e : Bool) (i : Nat) :
    FieldBeat.breaks (logAt (seed w) (stamp w (probe w)) (spot w w) e) i ↔
      (parity w^^e)=true ∧ i=deadline w := (probeClock w e).time i

theorem localBreaks (w : Word) (e : Bool) (i : Nat) :
    let t := stamp w (probe w)
    let j := spot w w
    FieldBeat.breaks (logAt (seed w) t j e) i ↔
      mark (pulseAt (seed w) t j e) j ∧ i=deadline w := by
  dsimp only
  rw [probeBreaks,mark,editsProbe]
  cases (parity w^^e) <;> simp [phase]

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Phase
