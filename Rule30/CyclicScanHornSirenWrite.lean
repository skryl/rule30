import Rule30.CyclicScanHornSirenProgram

/-! Read every pending source bit and every appended word. The four-bit flag also occurs literally at +2 through +5. Both middle ones are high together precisely on a flag emission. -/
namespace Rule30.CyclicScan.HornSiren
open HiddenTile.Holly
open HiddenTile.Holly.Home.Nine
open Rotor.Front.Pair.Compass.Siren (flag Burst)
open Key
set_option Elab.async false

open Rotor.Front.Pair.Compass.Pulse (Word)

def pins (x : Row) := [x 2,x 3,x 4,x 5]

def payload (x : Row) : Word :=
  if x 5 then []
  else [x 6,x 3,x 4,x 2] ++ (if x 0 then [x 0,x (-7),x (-6),x (-5)] else [])

variable {x y : Row} {s : Plan} {b : Bool} {q : Key} {i : Phase}

theorem controls (h : Held x (turn (op 26) y) i) :
    Rule30.Packet.Has x (-19) 19 327684 := by
  have g := safe 0
  change (guard 327684 && true)=true at g
  have r : guard 327684=true := by simpa using g
  let z := issue (op 26).alt 1031 (load (op 26).post y)
  exact (Routing.Op.readied (shielded r) (y:=load [0,0] z) h.base).1

/-- x5 is a separate, active-low presence bit. x0 distinguishes an
eight-bit emission from a four-bit emission on a live output. -/
theorem writtenAt (h : Held x (turn (op 26) y) (afterWrite q b)) :
    payload x=send q b ∧ x 5=(!on q b) ∧
    (pins x=flag ↔ send q b=flag) ∧ (x 3=true ∧ x 4=true ↔ send q b=flag) := by
  have a := controls h
  have b7 : x (-7)=false := (a 12 (by decide)).symm
  have b6 : x (-6)=false := (a 13 (by decide)).symm
  have b5 : x (-5)=false := (a 14 (by decide)).symm
  have r (j : Nat) (l : j<8) : x j=(data (afterWrite q b)).testBit j := by
    have z : 8≤width (afterWrite q b) := (by decide : ∀i,8≤width i) _
    simpa only [Int.zero_add] using (h.word j (by omega)).symm
  unfold payload pins
  rw [b7,b6,b5]
  have r0 : x 0=(data (afterWrite q b)).testBit 0 := r 0 (by decide)
  have r2 : x 2=(data (afterWrite q b)).testBit 2 := r 2 (by decide)
  have r3 : x 3=(data (afterWrite q b)).testBit 3 := r 3 (by decide)
  have r4 : x 4=(data (afterWrite q b)).testBit 4 := r 4 (by decide)
  have r5 : x 5=(data (afterWrite q b)).testBit 5 := r 5 (by decide)
  have r6 : x 6=(data (afterWrite q b)).testBit 6 := r 6 (by decide)
  rw [r0,r2,r3,r4,r5,r6]
  cases q <;> cases b <;> decide +kernel

theorem Ready.writes (g : Ready x s b) (k : Nat) :
    let z := run x (writeTime k)
    payload z=send (s k) b ∧ z 5=(!on (s k) b) ∧
    (pins z=flag ↔ send (s k) b=flag) ∧
    (z 3=true ∧ z 4=true ↔ send (s k) b=flag) := by
  have h := (g.post k).ready
  rw [lookup _ _ _ (by decide)] at h
  exact writtenAt h

theorem Ready.pop {p : Nat} (g : Ready x (key p) b) (k : Nat) :
    let z := run x (writeTime k)
    let head := !run x (readTime k) 7
    ∃v : Word,(orbit p b k).tape=head::v ∧
      (orbit p b (k+1)).tape=v++payload z ∧
      z 5=(!head) ∧ (pins z=flag ↔ Burst (payload z)) := by
  obtain ⟨v,h,a⟩ := HornSiren.pop p b k
  obtain ⟨d,e,f,_⟩ := g.writes k
  dsimp only
  rw [g.head,Bool.not_not,d,written]
  exact ⟨v,h,a,e,f⟩

end Rule30.CyclicScan.HornSiren
