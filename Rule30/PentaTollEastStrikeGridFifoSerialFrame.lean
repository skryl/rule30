import Rule30.PentaTollEastStrikeGridFifoSerialDispatch
import Rule30.PentaTollEastStrikeGridFifoSerialSimulation

/-! Split each cyclic tag step into unconditional-pop and conditional-push
microsteps. A push is tested before the pop, so the old head is still
present throughout its appendant. Every microstep leaves an exact record
behind the delimiter and increases the physical word size by 3B. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Serial.Frame
open Dispatch
set_option Elab.async false
set_option maxHeartbeats 1700000
set_option maxRecDepth 710

abbrev Op := Option Bool

def packet (a : Option Bool) :=
  List.ofFn fun j : Fin 8 => (Two.Feedback.Five.packet (Block.packet none a)).testBit j.val

def header (d q : Nat) (a : Option Bool) := packet a ++ digits d q

def letters : Word → Word
  | [] => []
  | b::w => true::b::letters w

def body (w h : Word) := letters w++false::h
def text (d q : Nat) (w h : Word) := header d q w.head?++body w h

def cost (n : Nat) (op a : Op) : Nat := match op,a with
  | none,some _ => n+4
  | some _,some true => n
  | _,_ => n+2

def debit (op a : Op) := cost 1572862 op a

def trace (op a : Op) : Word :=
  a.isSome::a.getD false::List.replicate (debit op a - 2) false

def push (b c : Bool) := if b then [c] else ([] : Word)

def act (op : Op) (w : Word) := match op,w with
  | _,[] => []
  | none,_::v => v
  | some c,b::_ => w++push b c

theorem sizePacket (a : Op) : (packet a).length=8 := List.length_ofFn
theorem sizeHeader (d q : Nat) (a : Op) : (header d q a).length=8+d := by
  rw [header,List.length_append,sizePacket,Dispatch.size]

theorem read (d q : Nat) (a : Op) (l : q<2^d) :
    number ((header d q a).drop 8)=q := by
  rw [header,←sizePacket a,List.drop_left,Dispatch.code _ _ l]

theorem sizeLetters (w : Word) : (letters w).length=2*w.length := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [letters,List.length_cons,List.length_cons,List.length_cons,ih]
    omega

theorem sizeText (d q : Nat) (w h : Word) :
    (text d q w h).length=9+d+2*w.length+h.length := by
  rw [text,List.length_append,sizeHeader,body,List.length_append,sizeLetters,List.length_cons]
  omega

theorem sizeTrace (op a : Op) : (trace op a).length=debit op a := by
  have l : 2≤debit op a := by
    rcases op with _|b <;> rcases a with _|(_|_) <;> exact Nat.le_of_ble_eq_true rfl
  rw [trace,List.length_cons,List.length_cons,List.length_replicate]
  omega

theorem sizeAct (op : Op) (w : Word) :
    2*(act op w).length+debit op w.head?=2*w.length+1572864 := by
  have e (n : Nat) : 2*(act op w).length+cost n op w.head?=2*w.length+(n+2) := by
    rcases op with _|c <;> rcases w with _|⟨(_|_),w⟩ <;> simp [act,cost,push] <;> omega
  exact e 1572862

theorem gain (d q r : Nat) (op : Op) (w h : Word) :
    (text d r (act op w) (trace op w.head?++h)).length=(text d q w h).length+1572864 := by
  rw [sizeText,sizeText,List.length_append,sizeTrace]
  have := sizeAct op w
  omega

theorem empty (d q : Nat) (w h : Word) : halted (text d q w h) ↔ w=[] := by
  rw [text,header,halted,List.append_assoc,List.getElem?_append_left (by rw [sizePacket];decide)]
  have u (a : Op) : (packet a)[5]?.getD false=a.isSome := by
    rcases a with _|(_|_) <;> decide +kernel
  rw [u]
  cases w <;> simp

theorem add (w v : Word) : letters (w++v)=letters w++letters v := by
  induction w with
  | nil => rfl
  | cons b w ih => rw [List.cons_append,letters,letters,ih];rfl

theorem parse {w u h g : Word} (e : body w h=body u g) : w=u ∧ h=g := by
  induction w generalizing u with
  | nil =>
    cases u with
    | nil => exact ⟨rfl,List.cons.inj e |>.2⟩
    | cons b u => simp [body,letters] at e
  | cons b w ih =>
    cases u with
    | nil => simp [body,letters] at e
    | cons c u =>
      change true::b::body w h=true::c::body u g at e
      have a := List.cons.inj (List.cons.inj e).2
      exact ⟨by rw [a.1,(ih a.2).1],(ih a.2).2⟩

theorem unique {d q r : Nat} {w u h g : Word}
    (l : q<2^d) (m : r<2^d) (e : text d q w h=text d r u g) :
    q=r ∧ w=u ∧ h=g := by
  have a := congrArg (List.take (8+d)) e
  have b := congrArg (List.drop (8+d)) e
  have t (q : Nat) (w h : Word) :
      (text d q w h).take (8+d)=header d q w.head? ∧ (text d q w h).drop (8+d)=body w h := by
    rw [text,←sizeHeader d q w.head?,List.take_left,List.drop_left]
    exact ⟨rfl,rfl⟩
  have c := (t q w h).1.symm.trans (a.trans (t r u g).1)
  have z := congrArg (fun v => number (v.drop 8)) c
  exact ⟨(read d q _ l).symm.trans (z.trans (read d r _ m)),
    parse ((t q w h).2.symm.trans (b.trans (t r u g).2))⟩

end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Serial.Frame
