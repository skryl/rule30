import Rule30.BobbinLogicTailPrimeRotorTerminal
import Rule30.BobbinRelayRailTwentyThreeParallelFieldFixedPort

/-!
Bootstrap the register at label 2. Every instruction is a single
positive bit in a fixed slot. A short passive suffix cancels the
program-length residue modulo 20. The answer is sampled on the
first occurrence of the same fifteen-cell word for every program.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
namespace Field.Pair.Prime.Rotor.Program
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)
open Finger (result)
open Terminal (First)

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

def pad (l : Nat) := (13*(1+565*l))%20
def epochs (l : Nat) := (1+565*l+3*pad l)/20
def west (l : Nat) := tape (Amplifier.chain 5) (Machine.Fixed.preload (pad l) entrance)
def seed (v : List Bool) := Rec.concat Finger.header 36
  (tape (Finger.layout v) (west v.length))
def wall (l : Nat) := 36+9586*l+756+56*pad l
def cap (l : Nat) := 4*epochs l+9
def bit (v : List Bool) := Amplifier.test (Finger.result v 2)
def rank (v : List Bool) := 4*epochs v.length+8+(bit v).toNat
def board (v : List Bool) := Terminal.board (seed v) (wall v.length) (cap v.length) 2
def last (l : Nat) := Terminal.date (cap l)-2
def size (l : Nat) := Terminal.extent (wall l) (cap l)+1
def clock (v : List Bool) := Terminal.date (rank v)-2

theorem start (v : List Bool) :
    Future (seed v) 36 (history.reverse++pattern 2) := by
  refine Race.Guard.agree (by decide) (Finger.start v) ?_
  intro i l
  rw [seed,Finger.prepare,Rec.concat,Rec.concat,if_pos l,if_pos l]

theorem source (v : List Bool) :
    Weight.State (seed v) 36 1 2 := by
  obtain ⟨p,m⟩ := Live.split (start v)
  exact ⟨p,⟨m⟩⟩

theorem register (v : List Bool) :
    Weight.State (seed v) (36+9586*v.length) (1+565*v.length) (Finger.result v 2) ∧
      drop (seed v) (36+9586*v.length)=west v.length := by
  have g := Finger.many v 2
  have l : drop (seed v) 36=tape (Finger.layout v) (west v.length) := Rec.tail _ _ _
  obtain ⟨a,b⟩ := Weight.cross g (by decide) (source v) l
  exact ⟨⟨a,b⟩,g.after l⟩

theorem charge (l : Nat) : 1+565*l+3*pad l=20*epochs l := by
  unfold epochs pad
  omega

theorem ready (v : List Bool) :
    Running (seed v) (wall v.length) (5*rank v) false ∧
      drop (seed v) (wall v.length)=entrance := by
  obtain ⟨f,l⟩ := register v
  obtain ⟨g,r⟩ := Amplifier.release (s:=Machine.Fixed.preload (pad v.length) entrance)
    5 (by omega) f l
  have h := Machine.Fixed.add3 (pad v.length) (by omega) g r
  have e := charge v.length
  rw [show Amplifier.length 5=756 by rfl,
    show 1+565*v.length+Amplifier.gain 5 (Finger.result v 2)+3*pad v.length=5*rank v by
      unfold rank bit Amplifier.gain;omega] at h
  exact h

theorem included (v : List Bool) : rank v≤cap v.length := by
  unfold rank cap;cases bit v <;> simp

theorem first (v : List Bool) (t : Nat) :
    First (board v) t ↔ t=clock v := by
  obtain ⟨h,d⟩ := ready v
  rw [board,Terminal.first (by unfold wall;omega) h d (included v)
    (by unfold Terminal.date;omega)]
  unfold clock Terminal.date
  omega

theorem decision (v : List Bool) (t : Nat) (e : First (board v) t) :
    Rule30.run (board v) t (-8953)=bit v := by
  obtain ⟨h,d⟩ := ready v
  have g := Terminal.answer (u:=2) (by unfold wall;omega) h d (included v) e 10
    (by unfold Terminal.date;omega)
  rw [show -8948-↑(Table.pin 10)=(-8953:Int) by decide,←board,
    show rank v=4*(epochs v.length+2)+(bit v).toNat by unfold rank;omega] at g
  exact g.trans (Terminal.low _ _)

theorem bound (v : List Bool) : clock v≤last v.length := by
  have h := included v
  unfold last clock Terminal.date;omega

theorem costs (l : Nat) :
    size l≤105662+28570*l ∧ last l≤67540+18984*l := by
  have e := charge l
  have f : pad l<20 := by unfold pad;omega
  unfold size Terminal.extent wall last Terminal.date cap
  omega

def anchor (l : Nat) := Terminal.origin (wall l) 2
def atCell (l i : Nat) : Int := ↑(anchor l)-↑(36+9586*i+6555:Nat)

private theorem warm (v : List Bool) (j : Nat) (l : j<36+9586*v.length) :
    steps (seed v) 2 j=Finger.seed v j := by
  rw [Finger.warm]
  apply Machine.Fixed.tickSame (n:=36+9586*v.length) _ _ _ l
  intro k hk
  rw [seed,Finger.prepare,Rec.concat,Rec.concat]
  split
  · rfl
  exact Prime.early _ _ _ _ (by rw [Finger.span_layout];omega)

theorem rest (v : List Bool) :
    drop (steps (seed v) 2) (36+9586*v.length)=fillTrace Switch.two (west v.length) := by
  have h : Future (seed v) 36 Switch.two.reverse := by
    have e : history.reverse++pattern 2=Switch.two.reverse++((history.reverse++pattern 2).drop 2) := rfl
    have f := start v
    rw [e] at f
    exact (Live.split f).1
  have t : trace (steps (seed v) 2) 36 2=Switch.two := h
  rw [Rec.split,Repeat.before,t,seed,Rec.tail,Switch.shifted,
      ←Finger.span_layout,Switch.load_tail]

theorem copied (v : List Bool) (p : Int)
    (l : -↑(36+9586*v.length:Nat)<p-↑(anchor v.length)) :
    board v p=Finger.board v (p-↑(anchor v.length)) := by
  unfold board Terminal.board Finger.board
  change RingScan.row (Terminal.clip _ _ _ _) (p-↑(anchor v.length))=_
  rw [RingScan.row,RingScan.row]
  split
  · rfl
  rw [Terminal.clip,if_pos (by unfold Terminal.extent wall;omega)]
  exact warm _ _ (by omega)

theorem fixed (v u : List Bool) (p : Int) (e : v.length=u.length)
    (l : p-↑(anchor v.length)≤ -↑(36+9586*v.length:Nat)) : board v p=board u p := by
  unfold board Terminal.board
  rw [←e]
  let j := (-(p-↑(anchor v.length))).toNat
  have jn : 36+9586*v.length≤j := by unfold j;omega
  change RingScan.row (Terminal.clip _ _ _ _) (p-↑(anchor v.length))=
    RingScan.row (Terminal.clip _ _ _ _) (p-↑(anchor v.length))
  rw [RingScan.row,RingScan.row,if_neg (by omega),if_neg (by omega)]
  change Terminal.clip _ _ _ _ j=Terminal.clip _ _ _ _ j
  rw [Terminal.clip,Terminal.clip]
  split
  · obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le jn
    have g := rest u
    rw [←e] at g
    rw [hi]
    exact congrFun ((rest v).trans g.symm) i
  rfl

theorem input (u v : List Bool) (b : Bool) :
    board (u++b::v) (atCell (u++b::v).length u.length)=b := by
  rw [copied _ _ (by unfold atCell;rw [List.length_append,List.length_cons];omega),
    atCell,show ↑(anchor (u++b::v).length)-↑(36+9586*u.length+6555:Nat)-
      ↑(anchor (u++b::v).length)= -↑(36+9586*u.length+6555:Nat) by omega]
  exact Finger.port u v b

theorem blank (v : List Bool) (p : Int)
    (h : p≤↑(anchor v.length)-↑(size v.length) ∨ ↑(anchor v.length)<p) :
    board v p=false := by
  apply Terminal.exterior
  unfold anchor size at h
  omega

end Field.Pair.Prime.Rotor.Program
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
