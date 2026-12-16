import Rule30.DoubleTapePentRadixCommandsQueue

/-! A single appendant, 001, and a single input, 1. Every turn has
exactly one high command. Its location moves through all three
slots on the unedited orbit, with identical unread continuations. -/
namespace Rule30.HiddenTile.Holly.Home.Radix.Commands.Rotation
open Queue (tape)
open Ivy.Fifo (line)
open Hub (first second third)
open Fir (view)

abbrev Index := Fin 3
def program : CTS.Program := ⟨1,by decide,fun _ => [false,false,true]⟩
def rules := Ivy.Fifo.table program
def code (r : Index) : Value := [0,6,5][r.val]!
def cursor (k : Nat) : Index := ⟨2*k%3,by omega⟩
def next (r : Index) : Index := ⟨(r.val+2)%3,by omega⟩
def date (r : Index) : Nat := 60489+1326*r.val
def place (r : Index) : Int := 4175-612*↑r.val
def writeDate (r : Index) : Nat := 65778+1326*r.val
def writePlace (r : Index) : Int := 1742-612*↑r.val
def suffix (r : Index) : Row :=
  let y := Station.deck (stream rules) 0
  if r=0 then head (rules 0) y else if r=1 then middle (rules 0) y else last (rules 0) y
def Live (x : Row) := Loaded x program [true]

theorem advance (k : Nat) : cursor (k+1)=next (cursor k) := by
  apply Fin.ext
  simp only [cursor,next]
  omega

theorem periodic (k : Nat) :
    cursor (3*k)=0 ∧ cursor (3*k+1)=2 ∧ cursor (3*k+2)=1 := by
  refine ⟨?_,?_,?_⟩ <;> apply Fin.ext <;> simp [cursor] <;> omega

theorem follows (k : Nat) : line program [true] k=tape (code (cursor k)) := by
  have h : ∀r : Index, Ivy.Fifo.takeOne (rules 0) (tape (code r))=tape (code (next r)) :=
    by decide +kernel
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Ivy.Fifo.tick,ih,advance]
    exact h _

theorem fits : Queue.Fits program [true] := by
  intro k
  rw [Queue.fits,follows,Queue.tape.round]

theorem deck (k : Nat) : Station.deck (stream rules) k=Station.deck (stream rules) 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h : Station.Repeats (stream rules) k 1 := ⟨by decide,fun _ _ => rfl⟩
    exact h.same.trans ih

theorem digits (r : Index) : first (code r)=(r==0) ∧ second (code r)=(r==1) ∧
    third (code r)=(r==2) := by decide +revert +kernel

variable {x : Row} {k : Nat} {q : Index}

theorem Live.ready (g : Live x) (k : Nat) :
    Ready (orbit x k) rules k (code (cursor k)) := by
  have h := Loaded.after g fits k
  rwa [follows,Queue.tape.round] at h

theorem Live.quiet (g : Live x) (t : Nat) :
    ¬found x t ∧ ¬detector.fires (run x t) ∧ run x (t+period) sensor=run x t sensor := by
  have a (k : Nat) : line program [true] k≠[] := by
    rw [follows]
    exact (by decide : ∀r : Index,tape (code r)≠[]) _
  refine ⟨?_,?_,Loaded.heartbeat g fits a t⟩
  · rw [Loaded.vertical g fits]
    rintro ⟨r,_,e⟩
    exact a _ e
  rw [Loaded.spatial g fits]
  rintro ⟨r,_,e⟩
  exact a _ e

theorem scan (g : Ready x rules k (code q)) (r : Index) :
    Issued (run x (date r)) (place r) (suffix r) (q==r) := by
  have s := g.scan
  rw [IssuedScan,(digits q).1,(digits q).2.1,(digits q).2.2,deck] at s
  rcases (by decide : ∀j : Index,j=0 ∨ j=1 ∨ j=2) r with rfl|rfl|rfl
  · exact s.one
  · exact s.two
  exact s.three

theorem Live.contact (g : Live x) (k : Nat) (r : Index) :
    Issued (run x (period*k+date r)) (place r) (suffix r) (cursor k==r) := by
  rw [run_add]
  exact scan (g.ready k) r

theorem Live.writer (g : Live x) (k : Nat) (r : Index) :
    run x (period*k+writeDate r) (writePlace r)=(cursor (k+1)==r) := by
  have h := (g.ready k).link
  have s := (g.contact (k+1) r).bit
  rw [Nat.mul_succ,Nat.add_assoc,run_add x (period*k)] at s
  rw [run_add,←s]
  rcases (by decide : ∀j : Index,j=0 ∨ j=1 ∨ j=2) r with rfl|rfl|rfl
  · exact h.1
  · exact h.2.1
  exact h.2.2

theorem Live.exactlyOne (g : Live x) (k : Nat) (r : Index) :
    run x (period*k+date r) (place r)=true ↔ cursor k=r := by
  rw [(g.contact k r).bit,beq_iff_eq]

theorem Live.dates (g : Live x) (k : Nat) :
    Issued (run x (period*(3*k)+60489)) 4175 (suffix 0) true ∧
    Issued (run x (period*(3*k+1)+63141)) 2951 (suffix 2) true ∧
    Issued (run x (period*(3*k+2)+61815)) 3563 (suffix 1) true := by
  have a := g.contact (3*k) 0
  have b := g.contact (3*k+1) 2
  have c := g.contact (3*k+2) 1
  rw [(periodic k).1] at a
  rw [(periodic k).2.1] at b
  rw [(periodic k).2.2] at c
  exact ⟨a,b,c⟩

end Rule30.HiddenTile.Holly.Home.Radix.Commands.Rotation
