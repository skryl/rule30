import Rule30.LampStopBorrowToggleContactOctetTurnEdit
import Rule30.Locality

/-!
Remove the terminal q2. The same seven moving sites now keep
updating forever on fixed periodic exteriors. For each finite
time interval an ordinary train has exactly the same light cone.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Guard.Octet.Wide.Endless
open Ruler (frame)
open Packet (Has)
open LampStop.Borrow.Toggle
open HiddenTile.Restart (Past)
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 6800

def stock : Row := fun i =>
  if i<201 then Turn.lead.testBit (i-9).toNat else Turn.pad.testBit ((i-201).toNat%20)
def board (w : Row) (x y : Bool) := Turn.load stock w x y
def edge (n : Nat) : Int := 201+20*↑(Turn.pads n false)
def word (x y a : Bool) (k : Nat) :=
  output (!x) (!a) (sequence x y a k).1 (sequence x y a k).2

variable {z w : Row} {x y : Bool} {t n i k : Nat}

theorem launch (w : Row) (x y : Bool) :
    Contact.Landed (board w x y) w (Turn.result x y) 1 :=
  Turn.launch stock w x y

theorem exteriors (v : List Write.Op) (x y : Bool) :
    Past (board (Contact.program v) x y) (-415-1152*↑v.length) ∧
    ∀i,201≤i → board (Contact.program v) x y (i+20)=board (Contact.program v) x y i := by
  refine ⟨Turn.exterior stock x y v,?_⟩
  intro i l
  simp only [board,Turn.load,stock,if_neg (show ¬i+20<6 by omega),
    if_neg (show ¬i+20=6 by omega),if_neg (show ¬i+20=7 by omega),
    if_neg (show ¬i+20=8 by omega),if_neg (show ¬i+20<201 by omega),
    if_neg (show ¬i<6 by omega),if_neg (show ¬i=6 by omega),if_neg (show ¬i=7 by omega),
    if_neg (show ¬i=8 by omega),if_neg (show ¬i<201 by omega)]
  rw [show (i+20-201).toNat%20=(i-201).toNat%20 by omega]

theorem literal (w : Row) (x y : Bool) :
    board w x y 7=y ∧ board w x y 8=x ∧
    ∀p q r,r≠7 → r≠8 → board w x y r=board w p q r :=
  Turn.literal stock w x y

private theorem pad_prefix {m : Nat} (l : i<20*m) :
    Turn.tail m i=Turn.pad.testBit (i%20) := by
  induction m generalizing i with
  | zero => omega
  | succ m ih =>
    rw [Turn.tail]
    split
    · rename_i e
      rw [Nat.mod_eq_of_lt e]
    rw [ih (by omega),show (i-20)%20=i%20 by omega]

theorem common (w : Row) (x y : Bool) (n : Nat) (r : Int) (l : r<edge n) :
    board w x y r=Turn.board w n false x y r := by
  have c : stock r=Turn.source n false r := by
    rw [stock,Turn.source]
    split
    · rfl
    exact (pad_prefix (by unfold edge at l;omega)).symm
  simp only [board,Turn.board,Turn.load,c]

theorem imitate (w : Row) (x y : Bool) (n t : Nat) (r : Int) (l : r+↑t<edge n) :
    Rule30.run (board w x y) t r=Rule30.run (Turn.board w n false x y) t r := by
  apply light_cone
  intro i _ e
  exact common _ _ _ _ _ (by omega)

theorem trajectory (w : Row) (x y : Bool) (k : Nat) :
    Has (Rule30.run (board w x y) (Turn.tick 1 k)) (first k) 7
      (word x y (Turn.result x y) k) := by
  let n := 2*k+2
  have e := (actual w n false x y).visits k (by unfold n;omega)
  simp only [expected,Turn.signal,Stride.output,
    decide_eq_false (by unfold n;omega : k≠n),Bool.false_and,Bool.xor_false] at e
  intro i l
  rw [imitate w x y n _ _ (by unfold n first Turn.tick Turn.siteAt edge Turn.pads;omega)]
  exact e i l

theorem reports (v : List Write.Op) (x y : Bool) (t : Nat) :
    let z := board (Contact.program v) x y
    Probe.detector.fires (Rule30.run z t) ↔
      ∃m,∃l : m<v.length,t=98+288*m+96 ∧ v[m]=.read ∧
        Rule30.run z (98+288*m) (-19)=true :=
  (launch _ _ _).finite t

theorem independent (x y : Bool) :
    let z := board (Contact.program [.read]) x y
    Rule30.run z 1 7=Turn.result x y ∧
    (∀t,Probe.detector.fires (Rule30.run z t) ↔ t=194 ∧ Turn.result x y=true) ∧
    ∀k,Has (Rule30.run z (Turn.tick 1 k)) (first k) 7 (word x y (Turn.result x y) k) :=
  ⟨(launch _ _ _).data,Guard.one (launch _ _ _),trajectory _ _ _⟩

theorem reprogram (w : Row) (x y : Bool) (i k : Nat) :
    let a := Turn.result x y
    let p := sequence x y a i
    let r := go (!x) (!a) (p.1+4) p.2 k
    Has (Rule30.run (edited (board w x y) i) (12288*k)) (first (i+k)) 7
      (output (!x) (!a) r.1 r.2) := by
  let n := 2*(i+k)+2
  have z := Wide.reprogram w n false x y (i:=i) (k:=k) (by unfold n;omega) (by unfold n;omega)
  simp only [Turn.signal,Stride.output,decide_eq_false (by unfold n;omega : i+k≠n),
    Bool.false_and,Bool.xor_false] at z
  dsimp only
  intro r l
  rw [z r l]
  symm
  apply light_cone
  intro s _ d
  rw [edited,edited,HiddenTile.Relay.put,HiddenTile.Relay.put]
  split
  · rw [imitate w x y n _ _ (by unfold n Turn.tick Turn.siteAt edge Turn.pads;omega)]
  exact imitate _ _ _ _ _ _ (by unfold n first Turn.tick Turn.siteAt edge Turn.pads at *;omega)

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Guard.Octet.Wide.Endless
