import Rule30.CopperOctaveDiagnostic

/-! One finite encoder handles all accepted words. Placement uses their length and a copy with the decisive symbol erased. The actual eight-appendant queue always sees the original word. -/
namespace Rule30.Copper.Octave
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass
open Queue.Binary (age body parse elapsed Move)
open Queue.Fast (Clock shape)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Tower.Sentry.Canal hiding extra
open Pulse (Word)
open Ruler (frame)
open Track.Latch.Pair (payload)
open GuardFork (Socket)
open Chant (program)
open Track.Latch.Silence (front_pick selected_at)
open Track (Triple High)
open Track.Latch (Emitter)
set_option Elab.async false
set_option maxRecDepth 4096

def height (u : Word) := (u.length/5).log2
def erase (u : Word) :=
  let j := 2*R (height u)
  u.take j ++ false::(u.drop j).tail
def board (u : Word) := host (height u) (epoch (height u)-age 0 (Weave.input (erase u)))
def make (s : Word → Socket) : Encoding where
  left := wall
  right := ⟨[false],by decide⟩
  start u := (s u).floor+1
  data u := (s u).patch (Weave.input u)

def code := make board

theorem generic (s : Word → Socket) (u : Word) :
    (make s).row u=(s u).encoding.row (Weave.input u) := by
  funext i
  simp only [Encoding.row,make,Socket.encoding]

variable {h : Nat} (z : Fill h) (b : Bool)

theorem recovered : height (word z b)=h := by
  rw [height,length,show 2^h*5/5=2^h by omega,Nat.log2_two_pow]

theorem masked : erase (word z b)=word z false := by
  have l : 2*R h=(left z).length := by rw [left,List.length_append,term,term];omega
  rw [erase,recovered,split,split z false,l,List.take_left,List.drop_left,List.tail_cons]

theorem common : board (word z b)=rig z := by
  rw [board,recovered,masked];rfl

theorem realized (u : Word) :
    code.row u=(board u).encoding.row (Weave.input u) := by
  exact generic board u

theorem mounted : code.row (word z b)=row z b := by
  rw [realized,common];rfl

theorem lengths :
    code.start (word z b)=(rig z).floor+1 ∧
      (code.data (word z b)).length=(rig z).cells := by
  simp only [code,make,common,Socket.patch,List.length_ofFn]
  constructor <;> first | rfl | trivial

theorem highest :
    let q := rig z
    Rightmost (row z true) (row z false) (q.clock.tap (rank h)-q.station) := by
  let q := rig z
  have y := q.clock.front (q.entry (tape z false)) (rank h)
  have a : q.ray≤q.clock.tap (rank h) := by
    have k : rank h≤q.command := by
      change rank h≤K h
      have := room h;unfold rank;omega
    exact Int.le_of_lt (q.clock.decreasing (Nat.lt_succ_of_le k))
  have e (b : Bool) (i : Int) (l : q.clock.tap (rank h)-q.station≤i) :
      row z b i=q.clock.row (q.entry (tape z b)) (q.station+i) := by
    rw [row,Socket.installed,Socket.start,Copper.place]
    exact q.above (tape z b) (q.station+i) (by omega)
  have d : q.entry (tape z true)=q.entry (tape z false)+2^rank h := by
    rw [Socket.entry,Socket.entry,shift,←Nat.add_assoc];rfl
  constructor
  · rw [e true _ (Int.le_refl _),e false _ (Int.le_refl _),d,
      show q.station+(q.clock.tap (rank h)-q.station)=q.clock.tap (rank h) by omega]
    exact y.1
  intro i l
  rw [e true _ (Int.le_of_lt l),e false _ (Int.le_of_lt l),d]
  exact y.2 _ (by unfold q at *;omega)

end Rule30.Copper.Octave
