import Rule30.CyclicScanHornRepairProgram

/-! Reading the physical head at +5 and writing at -7 through +7. The output has a separate presence test at +3 and literal flag pins at +4 through +7. The nick leaves 0010 present. The five sites remove the whole appendant. -/
namespace Rule30.CyclicScan.HornRepair
open HiddenTile.Holly
open HiddenTile.Holly.Home.Nine hiding yes blank
open Rotor.Front.Pair.Compass.Siren (flag Burst)
open Key Mode Edit Test
set_option Elab.async false

open Rotor.Front.Pair.Compass.Pulse (Word)
open Rotor.Front.Pair.Compass.Siren (test)
open HiddenTile.Ivy.Bud (Stored)

def pins (x : Row) : Word := [x 4,x 5,x 6,x 7]

def payload (x : Row) : Word :=
  if x 3 then [] else [x 0,x 5,x 6,x 2] ++
    (if x 0 then [x (-7),x (-6),x (-5),x (-4)] else [])

def Display (x : Row) (w : Word) :=
  payload x=w ∧ x 3=w.isEmpty ∧ (pins x=flag ↔ w=flag) ∧
  (x 5=true ∧ x 6=true ↔ w=flag) ∧ (Burst w ↔ w=flag)

def WordOK (n : Nat) (w : Word) :=
  (if n.testBit 3 then [] else [n.testBit 0,n.testBit 5,n.testBit 6,n.testBit 2] ++
    (if n.testBit 0 then zero else []))=w ∧
  n.testBit 3=w.isEmpty ∧
  ([n.testBit 4,n.testBit 5,n.testBit 6,n.testBit 7]=flag ↔ w=flag) ∧
  (n.testBit 5=true ∧ n.testBit 6=true ↔ w=flag) ∧
  (Rotor.Front.Pair.Compass.Siren.alarm w=true ↔ w=flag)

theorem table (q : Key) (m : Mode) :
    WordOK (data (afterWrite q m)) (send q m) := by
  cases q <;> cases m <;> unfold WordOK <;> decide +kernel

theorem replacements (e : Edit) : WordOK (box e) (change e) := by
  cases e with
  | nick => unfold WordOK;decide
  | skipTwin r => change WordOK 396 [];unfold WordOK;decide

variable {x y : Row} {p k l n : Nat} {s : Test} {w : Word}

theorem readPacket (h : Stored x (turn (op 26) y) l n) (a : 8≤l) (good : WordOK n w) :
    Display x w := by
  have g := safe 0
  change (guard 327684 && true)=true at g
  have b : guard 327684=true := by simpa using g
  let z := issue (op 26).alt 1031 (load (op 26).post y)
  have u : Packet.Has x (-19) 19 327684 :=
    (Routing.Op.readied (shielded b) (y:=load [0,0] z) h.base).1
  have b7 : x (-7)=false := (u 12 (by decide)).symm
  have b6 : x (-6)=false := (u 13 (by decide)).symm
  have b5 : x (-5)=false := (u 14 (by decide)).symm
  have b4 : x (-4)=false := (u 15 (by decide)).symm
  have r (j : Nat) (v : j<8) : x j=n.testBit j := by
    simpa only [Int.zero_add] using (h.word j (by omega)).symm
  unfold Display payload pins
  rw [b7,b6,b5,b4,←test]
  have r0 : x 0=n.testBit 0 := r 0 (by decide)
  have r2 : x 2=n.testBit 2 := r 2 (by decide)
  have r3 : x 3=n.testBit 3 := r 3 (by decide)
  have r4 : x 4=n.testBit 4 := r 4 (by decide)
  have r5 : x 5=n.testBit 5 := r 5 (by decide)
  have r6 : x 6=n.testBit 6 := r 6 (by decide)
  have r7 : x 7=n.testBit 7 := r 7 (by decide)
  rw [r0,r2,r3,r4,r5,r6,r7]
  exact good

theorem Here.writes (g : Here x p s k) :
    Display (picture x p s (writeTime k)) (push p s k) := by
  change Display (stage x p s (7*k+3)) _
  rw [post]
  have h := g.packet
  have d := readPacket h ((by decide : ∀i,8≤width i) _) (table (key p k) (mode p s k))
  cases s with
  | clean b => exact d
  | patch e =>
    rw [actOn,push,revise]
    by_cases a : k=atPop p e
    · subst k
      rw [if_pos rfl,if_pos rfl]
      have v := cuts p e
      rw [writing,v.1,v.2.2] at h
      exact readPacket (update e h) (by decide) (replacements e)
    rw [if_neg a,if_neg a]
    exact d

theorem Here.reads (g : Here x p s k) :
    picture x p s (readTime k) 5=head p s k :=
  (((show Aligned _ _ _ _ from g).word 5 ((by decide : ∀i,5<width i) _))).symm.trans (liveHead _ _)

theorem physicalPop (g : Ready x p (sourceBit s)) (k : Nat) :
    let z := picture x p s (writeTime k)
    let bit := picture x p s (readTime k) 5
    ∃v,queue p s k=bit::v ∧ queue p s (k+1)=v++payload z ∧
      payload z=revise p s k (Rotor.Front.Pair.Compass.Bell.emit compiled k bit) ∧ z 3=(payload z).isEmpty ∧
      (pins z=flag ↔ Burst (payload z)) := by
  have a := here (s:=s) g k
  obtain ⟨v,u,f⟩ := pop p s k
  obtain ⟨d,e,h,_,j⟩ := a.writes
  dsimp only
  rw [a.reads,d]
  exact ⟨v,u,f,push_eq _ _ _,e,h.trans j.symm⟩

end Rule30.CyclicScan.HornRepair
