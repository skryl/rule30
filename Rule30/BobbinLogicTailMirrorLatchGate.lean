import Rule30.BobbinLogicTailMirrorLatchReturn
import Rule30.BobbinLogicTailMirrorLatchDispatch

/-! Two stored bits, each represented twice, are repeatedly toggled.
After any programmed number of returns the four live registers supply
the complementary rails of one gate. The gate result in turn addresses
one of two arbitrary state continuations. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Mirror.Latch
open Drift (Sends convert realizes flat)
set_option Elab.async false

def listen : Tape := 1::flat 10
def front (op : Op) := convert listen (readIn false) (loader op)
def first := convert (readOut false) (readIn false) []
def second (op : Op) := convert (readOut false) (readIn true) (script op)
def third := convert (readOut true) (readIn true) []
def fourth (op : Op) (f : Bool → State) := convert (readOut true) (flat 11) (finish op f)

def lanes (op : Op) (a b : Bool) (f : Bool → State) : Layout :=
  [(a,first),(b,second op),(b,third),(a,fourth op f)]

def bank (op : Op) (a b : Bool) (f : Bool → State) :=
  front op++(cell a++first++(cell b++second op++(cell b++third++(cell a++fourth op f))))

theorem extract (op : Op) (a b : Bool) (f : Bool → State) :
    turns ⟨1,bank op a b f⟩ 11=⟨4,wired op a b f⟩ := by
  have ga := (direct a).join (realizes (readOut false) (readIn false) [] rfl)
  have gb := (direct b).join (realizes (readOut false) (readIn true) (script op) rfl)
  have gc := (inverted b).join (realizes (readOut true) (readIn true) [] rfl)
  have gd := (inverted a).join (realizes (readOut true) (flat 11) (finish op f) rfl)
  have g := (realizes listen (readIn false) (loader op) rfl).join
    (ga.join (gb.join (gc.join gd)))
  have h : Sends listen (bank op a b f) (flat 11) (wired op a b f) := by
    simpa only [bank,front,first,second,third,fourth,wired,center,List.append_nil,
      List.append_assoc] using g
  have t := Scale.closes (p:=1) (q:=4) (a:=bank op a b f) (i:=listen)
    (by rw [h.1];rfl)
  rw [h.2] at t
  exact t

def board (n : Nat) (op : Op) (a b : Bool) (f : Bool → State) :=
  install n (front op) (lanes op a b f)

theorem returned (n : Nat) (op : Op) (a b : Bool) (f : Bool → State) :
    turns ⟨1,board n op a b f⟩ (3*n)=⟨1,bank op (flip n a) (flip n b) f⟩ := by
  rw [board,run,lanes,contents,contents,contents,contents,contents,List.append_nil]
  rfl

def value (n : Nat) (op : Op) (a b : Bool) := eval op (flip n a) (flip n b)

theorem stored (n : Nat) (op : Op) (a b : Bool) (f : Bool → State) :
    turns ⟨1,board n op a b f⟩ (3*n+28)=Cell.load (value n op a b) (dispatch f) := by
  rw [turns.add,returned,show 28=11+17 by rfl,turns.add,extract,compute]
  rfl

theorem select (n : Nat) (op : Op) (a b : Bool) (f : Bool → State) :
    turns ⟨1,board n op a b f⟩ (3*n+44)=f (value n op a b) := by
  rw [show 3*n+44=3*n+28+16 by omega,turns.add,stored,resume]

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Mirror.Latch
