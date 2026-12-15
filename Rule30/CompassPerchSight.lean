import Rule30.CompassPerchVisit

/-!
The two raw words at the physical intersection. The temporal
word stays at one absolute site through its six ticks. The
location of that site is selected separately for each visit.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Perch

open Ruler (frame)
open Pulse (Word)
open CTS (Program)
open Plan (Target)
open Queue (panel skip)

def ray (p : Program) (w : Word) (i : Nat) :=
  beam (board p w) (index p w i)
def whenAt (p : Program) (w : Word) (i t : Nat) :=
  (panel p).P*(t+skip (index p w i) false)
def look (p : Program) (w : Word) (i t : Nat) :=
  frame ((code p).row w) (whenAt p w i t)

def witness (x : Row) (t : Nat) (j : Int) :=
  down (run x t) j=true ∧ across (run x (t+5)) j=true

theorem shiftRead (x : Row) (t : Nat) (j : Int) :
    cross (frame x t) j=true ↔ witness x t (j+↑t+5) := by
  have h : frame x t=translate (run x t) (↑t) := by
    funext i
    rw [translate,frame,Int.add_comm]
  rw [h,cross,witness,run_add,Bool.and_eq_true]
  simp only [across,down,translated,translate]
  rw [and_comm]
  simp only [←Int.add_assoc, Int.add_comm (↑t:Int) j]

def hit (x : Row) (a : Nat) (r : Int) :=
  ∃ u≤308, witness x (a+u) (r+↑(a+u:Nat)+5)

theorem hit_iff (x : Row) (a : Nat) (r : Int) :
    hit x a r ↔ Joint (frame x a) r := by
  simp only [hit,Joint,←shiftRead,Ruler.add]

theorem head (v : Word) : lit v=true ↔ v.head?=some true := by
  cases v <;> simp [lit]

theorem reading {p : Program} {w : Word} {i t : Nat} (h : Visit p w i t) :
    let x := look p w i t
    let j := ray p w i
    let b := (current p w i).tape.head?=some true
    (Joint x j ↔ b) ∧ (Spatial x j ↔ b) ∧ (Temporal x j ↔ b) := by
  have a := observe (board p w) (tail p w) _ (current p w i).tape (covered p w i)
  dsimp only at a ⊢
  rw [←(linked h).2.1,head] at a
  have e : look p w i t=(panel p).after (view p w t) (skip (index p w i) false) := by
    change (panel p).after ((code p).row w) (t+_)=_
    rw [Queue.Panel.plus];rfl
  rw [e]
  exact a

theorem literal {p : Program} {w : Word} {i t : Nat} (h : Visit p w i t) :
    hit ((code p).row w) (whenAt p w i t) (ray p w i) ↔
      (current p w i).tape.head?=some true := by
  rw [hit_iff]
  exact (reading h).1

def chosen (p : Target) (w : Word) (i t : Nat) :=
  Visit p.prog w i t ∧ i%p.prog.size=p.mark.val ∧
  hit ((code p.prog).row w) (whenAt p.prog w i t) (ray p.prog w i)

theorem marked (p : Target) (w : Word) (i : Nat) :
    p.marked (current p.prog w i) ↔ ∃ t, chosen p w i t := by
  rw [Plan.Target.marked]
  constructor
  · rintro ⟨f,g⟩
    obtain ⟨t,h⟩ := arrives p.prog w i (fun z => by rw [z] at g;contradiction)
    have y := congrArg Fin.val ((linked h).1.symm.trans f)
    rw [phase] at y
    exact ⟨t,h,y,(literal h).mpr g⟩
  rintro ⟨t,h,y,g⟩
  exact ⟨(linked h).1.trans (Fin.ext ((phase ..).trans y)),(literal h).mp g⟩

theorem exact (p : Target) (w : Word) :
    Halts CTS.next p.marked (CTS.initial p.prog w) ↔ ∃ i t, chosen p w i t :=
  exists_congr (marked p w)

end Rule30.Rotor.Front.Pair.Compass.Perch
