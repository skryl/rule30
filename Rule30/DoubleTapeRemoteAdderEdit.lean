import Rule30.DoubleTapeRemoteAdder

/-!
A single sum edit anywhere in the adder. It changes the terminal
overflow verdict precisely when every higher column propagates.
The alarm is stationary. The possible first hit keeps its date.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Remote.Adder
open Two.Feedback
open Five.Add (Column)
open Five.Add.Word (propagates)
open Pent.Rewrite.Report renaming duration → ticks
set_option Elab.async false

theorem distinction (w : List Column) (b : Bool) :
    Five.Add.Word.carry w b≠Five.Add.Word.carry w (!b) ↔ propagates w := by
  induction w generalizing b with
  | nil => cases b <;> simp [Five.Add.Word.carry,propagates]
  | cons u w ih =>
    have a : propagates (u::w) ↔ u.x≠u.y ∧ propagates w := by simp [propagates]
    rw [a,Five.Add.Word.carry,Five.Add.Word.carry]
    by_cases e : u.x=u.y
    · have v : u.carry b=u.carry (!b) := by
        rw [Column.carry,Column.carry,e]
        cases u.y <;> cases b <;> decide
      simp [e,v]
    have v (q : Bool) : u.carry q=q := by
      rw [Column.carry]
      revert e
      cases u.x <;> cases u.y <;> cases q <;> decide
    rw [v,v,ih,and_iff_right e]

structure Edit where
  k : Nat
  low : List Column
  here : Column
  high : List Column
  input : Bool

namespace Edit

def word (e : Edit) := e.low++e.here::e.high
def normal (e : Edit) := row e.k e.word e.input
def unit (e : Edit) := source e.k e.word e.input
def date (e : Edit) := Pent.Adder.date e.k e.low.length
def turns (e : Edit) := index (ticks (program e.k e.word))
def position (e : Edit) := Pent.Adder.site e.k e.low.length+(2-site e.turns)
def flip (e : Edit) := Pent.Adder.alter e.unit e.k e.low.length true
def altered (e : Edit) := shift (shift e.flip (-2)) (site e.turns)
def rest (e : Edit) := Pent.Adder.remaining e.k e.low.length e.high.length
def bit (e : Edit) := Pent.Adder.endBit e.low e.here e.high e.input true

theorem live (e : Edit) :
    Pent.Adder.Ready e.unit e.k (e.low++e.here::e.high) Five.Velocity.arm e.input :=
  ready _ _ _

theorem local_bit (e : Edit) :
    run e.normal e.date e.position=e.here.total (Five.Add.Word.carry e.low e.input) := by
  have v := e.live.digits.2.2.2
  dsimp only [unit,source,lab] at v
  rw [translated,shift] at v
  exact v

theorem one (e : Edit) (i : Int) :
    e.altered i≠run e.normal e.date i ↔ i=e.position := by
  have a : run e.unit e.date (i+site e.turns+ -2)=run e.normal e.date i := by
    rw [unit,source,lab,translated,shift,normal,turns]
    congr 1;omega
  rw [altered,shift,shift,←a,flip,date,Pent.Adder.one,position]
  omega

theorem time (e : Edit) : ticks (program e.k e.word)=e.date+e.rest := by
  rw [duration,date,rest,Pent.Adder.lengths,word,List.length_append,List.length_cons]
  congr 1;omega

theorem terminal (e : Edit) : Terminal (shift e.flip (-2)) e.rest (!e.bit) := by
  obtain ⟨l,t⟩ := e.live.resume true
  have s := Pent.Rewrite.at_phase t
  constructor
  · rw [translated];exact l
  · rw [translated];exact s.1
  rw [translated];exact s.2

theorem room (e : Edit) : index e.rest≤e.turns := by
  rw [turns,e.time]
  unfold index
  omega

theorem first (e : Edit) (t : Nat) :
    First e.altered t ↔ e.date+t=day e.k e.word ∧ e.bit=true := by
  rw [altered,e.terminal.first e.room]
  have a : day e.k e.word=e.date+Remote.date e.rest e.turns := by
    rw [day,delay,turns,e.time,Remote.date,Remote.date]
    omega
  rw [a,Nat.add_left_cancel_iff]
  simp

theorem eventual (e : Edit) : alarm.eventually e.altered ↔ e.bit=true := by
  rw [altered,e.terminal.eventually e.room]
  simp

theorem causal (e : Edit) :
    (¬(alarm.eventually e.normal ↔ alarm.eventually e.altered)) ↔ propagates e.high := by
  rw [normal,detects,eventual,←show Five.Add.Word.carry e.word e.input=true ↔
    2^e.word.length≤Five.Add.Word.X e.word+Five.Add.Word.Y e.word+e.input.toNat from
    Five.Add.Word.overflow _ _,word,Five.Add.Word.carry_append,Five.Add.Word.carry,bit,
    Pent.Adder.endBit,Pent.Adder.forwarded,Bool.xor_true,←distinction e.high
      (e.here.carry (Five.Add.Word.carry e.low e.input))]
  exact not_congr Bool.eq_iff_iff.symm

theorem quiet (e : Edit) (t : Nat) (l : t≤e.date) : ¬alarm.fires (run e.normal t) := by
  intro f
  have d := ((Remote.terminal (program e.k e.word) (Pent.Adder.phase e.input)).sound
    (Nat.le_refl _) f).1
  rw [Remote.date,e.time] at d
  omega

end Edit
end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Remote.Adder
