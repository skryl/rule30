import Rule30.CompassBellApertureSevenSoundRelayResponse

/-! The first control is the real Queue tap. Flipping it erases
the generated mark and complements the first input to the AND.
The subsequent commands process the rest of the data as before. -/
namespace Rule30.Watched.Control.Seven.Edge.Sound.RelayGate.Fold
open SparseTag (Bits)
open Rotor.Front.Pair.Compass
open Queue.Tower.Sentry
open Queue.Tower.Sentry renaming flip → flipCell

variable (v : Bits) (b c : Bool)

def cut := Canal.Fork.cut (clock v b c) 4 196

theorem position : (clock v b c).tap 4+196=contactAt v.length := by
  rw [clock,Mark.tap,Mark.ray,size,(geometry _).1,Int.sub_add_cancel]

theorem row : (clock v b c).x=cells v b c := by
  simp only [clock,Mark.clock,Mark.Stem.clock,Mark.mount,cells]

theorem edited :
    cut v b c=flipCell (run (cells v b c) 196) (contactAt v.length) := by
  rw [cut,Canal.Fork.cut,row,show (↑(196:Nat):Int)=196 from rfl,position]

theorem single (i : Int) :
    cut v b c i≠run (code.row (data v b c)) 196 i ↔ i=contactAt v.length := by
  rw [layout,edited]
  by_cases a : i=contactAt v.length <;> simp [flipCell,Queue.Tower.trial,a]

theorem erased :
    let q := clock v true c
    ¬q.Mark 2 1 (Canal.Fork.viewed q 4 196 0) :=
  Canal.Fork.noMark (c:=clock v true c) (n:=49) (j:=3) (v:=[]) rfl
    (Canal.Fork.contrast (t:=196) (d:=0) (m:=49) rfl) _ _

theorem swapped :
    Result (cut v b c) 196 (error v.length) ((!b) && (parity v ^^ c)) := by
  let x := cells v b c
  let m := contactAt v.length
  let y := Canal.Latch.fit x 196 m (cut v b c)
  have e : run y 196=cut v b c := by
    funext i
    rw [show y=Canal.Latch.fit x 196 m (cut v b c) from rfl,
      (Canal.Latch.fitted _ _ _ _).1]
    change (if i≤m then cut v b c i else run x 196 i)=_
    split
    · rfl
    rw [edited,flipCell,Queue.Tower.trial,if_neg (by change i≠m;omega)]
  have p : Ready y 196 (script v c) := RelayGate.change (prepared v b c) (by
    intro i l
    rw [size,(geometry _).1] at l
    rw [e,edited,flipCell,Queue.Tower.trial,if_neg (by omega)])
  have g := deliver p
  have f : run y 196 (contactAt v.length)=(!b) := by
    rw [e,edited,flipCell,Queue.Tower.trial,if_pos rfl,contact]
  rw [size,(geometry _).1,(geometry _).2.1,f,truth] at g
  rw [←e]
  exact response g (by unfold endAt;omega)

theorem experiment (a : (parity v ^^ c)=true) :
    let q := clock v true c
    let t := error v.length
    q.Enabled FirstMark.prog ∧
    q.Move 2 (Queue.data FirstMark.prog).length (q.row 0) 49 ∧
    q.Mark 2 1 (q.row 49) ∧
    ¬q.Mark 2 1 (Canal.Fork.viewed q 4 196 0) ∧
    Break q.x t ∧ Two.Both q.x (t+98) ∧
    Landing.InPhase (cut v true c) 196 ∧
    ¬alarmBit.eventually (cut v true c) ∧ ¬Two.alarm.eventually (cut v true c) := by
  obtain ⟨x,h,f,g,_⟩ := generation v c
  have e := (main v true c).1 ⟨rfl,a⟩
  rw [←x] at e
  exact ⟨h,f,g,erased v c,e.1,e.2,(swapped v true c).2 rfl⟩

end Rule30.Watched.Control.Seven.Edge.Sound.RelayGate.Fold
