import Rule30.DrumPitchLogicOrbit

/-! Ultimately periodic programs have ultimately periodic western stock.
Pitch's child addresses on each live slot retain both their timing and
their Boolean meaning, independently of the selected update. -/
namespace Rule30.DrumPitch.Carry.Duplex.Socket.Logic
open DrumMirror.Rail (shift)
open Rotor.Front.Pulse (eventuallyRepeats half_period)
open Penta
set_option Elab.async false
set_option maxHeartbeats 5000000

variable {R : Nat}

theorem previous (p : Program) (h : 2≤R) (u : Data) (tail : Row) (j : Nat) (l : 0<j) :
    Stored p R j (station (row p R u tail) (20*R*j)) (state p u j) := by
  cases j with
  | zero => omega
  | succ j =>
    have a : blocks (depth R)=20*R := Duplex.size R h
    rw [Nat.mul_succ,← a,transition,a,state]
    exact (epoch p h u tail j).store h

theorem periodic (p : Program) (h : 2≤R) (u : Data) (tail : Row)
    (a d : Nat) (ha : 0<a) (hd : 0<d) (cycle : ∀j,a≤j → p (j+d)=p j) :
    eventuallyRepeats (row p R u tail) := by
  have same (j m : Nat) (l : a≤j) : tape p R (j+d) m=tape p R j m := by
    unfold tape
    induction m generalizing j with
    | zero => rfl
    | succ m ih =>
      rw [Supply.tape,Supply.tape,show j+d+1=j+1+d by omega,ih _ (by omega)]
      simp only [script,cycle j l]
  have pos : 0<20*R*d := Nat.mul_pos (by omega) hd
  have eq := Nat.mul_add (20*R) a d
  have room := Nat.le_mul_of_pos_right (20*R) ha
  apply half_period (39*(20*R*(a+d))-17) (39*(20*R*a)-17) (57*(20*R*d))
    (10-57*↑(20*R*(a+d):Nat)) (by omega)
  intro i l
  let j := i-10+57*↑(20*R*(a+d):Nat)
  have neg : j<0 := by unfold j; omega
  have z := (previous p h u tail (a+d) (by omega)).left h j neg
  have v := (previous p h u tail a ha).left h j neg
  change ∀j m,a≤j → Supply.tape (script p R) (j+d) m=Supply.tape (script p R) j m at same
  rw [station,DrumMirror.Rail.shift,west,Supply.west,same a _ (Nat.le_refl _)] at z
  rw [station,DrumMirror.Rail.shift,west,Supply.west] at v
  rw [Ruler.frame,Ruler.frame,
    show i+↑(39*(20*R*(a+d))-17:Nat)=j-(7+18*↑(20*R*(a+d):Nat)) by unfold j; omega,
    show i+↑(57*(20*R*d):Nat)+↑(39*(20*R*a)-17:Nat)=j-(7+18*↑(20*R*a:Nat)) by unfold j; omega]
  exact z.trans v.symm

theorem nandStock (h : 2≤R) (u : Data) (tail : Row) :
    eventuallyRepeats (row (fun _ => nandWrite) R u tail) :=
  periodic _ h u tail 1 1 (by decide) (by decide) (fun _ _ => rfl)

theorem columns (p : Program) (h : 2≤R) (u : Data) (tail : Row) (j : Nat)
    (r : Bool) (i : Nat) (l : i<20*R) (e : i%5=Pitch.column r) :
    let v := state p u j
    Tern.lamp (row p R u tail) (Pitch.issued R j i)=
      (decide (i<15*R) && (front v && decide (rear v=r))) := by
  have g := (observe p h u tail j).2.2.1 i l
  have w : watched i=true := by cases r <;> simp [watched,e,Pitch.column]
  have b : decide (i%5=2)=r := by cases r <;> simp [e,Pitch.column]
  have z := g.2 w
  rw [← atLamp,← compose,value,b] at z
  rw [Pitch.issued,Pitch.width,← atLamp]
  exact z

theorem child {Q : Type} (c : Pitch.Code Q) (p : Program) (u : Data) (tail : Row)
    (j : Nat) (r : Bool) (i : Nat) (l : i<3) (a : Triad.Token Q) :
    let v := state p u j
    Tern.lamp (row p c.size u tail) (Pitch.issued c.size j (Pitch.whenAt c r i a))=
      (front v && decide (rear v=r)) := by
  have b := Pitch.bounded c r l a
  have z := columns p c.large u tail j r _ (by exact Nat.lt_of_lt_of_le b (by omega))
    (Pitch.aligned c r i a)
  simpa only [decide_eq_true b,Bool.true_and] using z

end Rule30.DrumPitch.Carry.Duplex.Socket.Logic
