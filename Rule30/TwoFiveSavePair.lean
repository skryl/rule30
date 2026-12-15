import Rule30.TwoFiveSave

/-!
Two independent rails on each packet. A physical XOR updates
the low rail. Three short keys exchange the roles of the two
bits and optionally propagate the digit just written to the
other rail. The same law holds for either value at the XOR site.
-/
namespace Rule30.Two.Feedback.Five.Save
open Recurrent
set_option Elab.async false

structure Bits where
  lo : Bool
  hi : Bool
  deriving Repr, DecidableEq

def Bits.code (v : Bits) : State := if v.lo then (if v.hi then 1 else 0) else (if v.hi then 4 else 3)
def Bits.value (v : Bits) := v.lo.toNat+2*v.hi.toNat
def bits (x : Row) : Bits := ⟨x 2,x 7⟩
def adjust (z : Row) (a : Int) (e : Bool) := if e then toggle z a else z
def settle (z : Row) (a : Int) : Row := fun i => run z 128 (i+a-61)
def cut (x : Row) (n : Nat) := run x (13*n+2)
def site (n : Nat) : Int := 1-6*n

theorem rails {x y : Row} {v : Bits} (h : Held x y v.code) : bits x=v := by
  have e : (packet v.code).testBit 2=v.lo ∧ (packet v.code).testBit 7=v.hi := by
    rcases v with ⟨a,b⟩
    exact (by decide +kernel : ∀ i j, (packet (Bits.code ⟨i,j⟩)).testBit 2=i ∧
      (packet (Bits.code ⟨i,j⟩)).testBit 7=j) a b
  rw [bits,←show (0:Int)+↑(2:Nat)=2 by decide,←show (0:Int)+↑(7:Nat)=7 by decide,
    ←h.data 2 (by decide),←h.data 7 (by decide),e.1,e.2]

theorem hole_eq (x : Row) (m : Nat) (k : Bool) (j : Int) :
    hole (frame x m) k j=cut x (m+stages k) (j-6*↑(m+stages k:Nat)) := by
  rw [hole,←frame_add]
  unfold frame
  rw [translate,←run_add]
  rfl

theorem flip_eq (x : Row) (m : Nat) (k e : Bool) :
    flip (frame x m) k e=fun j =>
      adjust (cut x (m+stages k)) (site (m+stages k)) e (j-6*↑(m+stages k:Nat)) := by
  funext j
  cases e <;> simp [flip,adjust,toggle,hole_eq,site]

theorem restore (x : Row) (m : Nat) (k e : Bool) :
    frame (resume (frame x m) k e) 6=
      settle (adjust (cut x (m+stages k)) (site (m+stages k)) e) (site (m+stages k)) := by
  funext j
  rw [resume,←frame_add,frame]
  unfold exit
  rw [flip_eq,translate,←run_add,translate,settle]
  congr 1 <;> try simp only [site]
  all_goals omega

theorem original (x : Row) (m : Nat) :
    settle (cut x m) (site m)=frame x (m+10) := by
  funext i
  rw [settle,cut,←run_add,frame]
  refine congr (congrArg (run x) ?_) ?_ <;> try simp only [site]
  all_goals omega

theorem one (z : Row) (a j : Int) : adjust z a true j≠z j ↔ j=a := toggle_one _ _ _

inductive Link where
  | plain
  | up
  | down
  deriving Repr, DecidableEq

namespace Link

def trigger (m : Link) (w : Bool) : Bool :=
  match m with
  | plain => false
  | up => !w
  | down => w

def keys (m : Link) : Maps.Program :=
  match m with
  | plain => [7,4,2]
  | up => [3,3,8]
  | down => [0,3,8]

def issue (m : Link) (d : Bool) := (gate false d).seq (Device.keys m.keys)
def next (m : Link) (v : Bits) (w : Bool) : Bits := ⟨v.hi ^^ m.trigger w,w⟩
def eval (m : Link) (d : Bool) (v : Bits) := m.next v (v.lo ^^ d)

def input (x : Row) := run x 13 (-7)
def wrote (x : Row) (e : Bool) := adjust (run x 15) (-5) e (-5)
def after (x : Row) (e : Bool) := settle (adjust (run x 15) (-5) e) (-5)

theorem cost (m : Link) (d : Bool) : (m.issue d).cost=11 := by cases m <;> rfl
theorem width (m : Link) : (Device.keys m.keys).tape.length=6 := by cases m <;> rfl
theorem returned (m : Link) (v : Bits) (d e : Bool) :
    (Device.keys m.keys).action (out false v.code d e)=(m.next v (v.lo ^^ d ^^ e)).code := by
  rcases v with ⟨a,b⟩
  cases m <;> decide +revert +kernel

theorem action (m : Link) (v : Bits) (d : Bool) :
    (m.issue d).action v.code=(m.eval d v).code := by
  have a := m.returned v d false
  rw [Bool.xor_false] at a
  exact a

variable {x y : Row} {v : Bits} {d : Bool} {m : Link}

theorem written (h : (m.issue d).Live x y v.code) (e : Bool) :
    bits x=v ∧ input x=d ∧ wrote x e=(v.lo ^^ d ^^ e) := by
  have a := Device.Live.split (d:=gate false d) (e:=Device.keys m.keys) h
  obtain ⟨l,g⟩ := wires (k:=false) (s:=v.code) (d:=d) a.1
  have c : answer false v.code d=(v.lo ^^ d) := by
    exact (by decide +kernel : ∀ a b j, answer false (Bits.code ⟨a,b⟩) j=(a ^^ j)) v.lo v.hi d
  rw [c,Bool.xor_false,hole] at g
  unfold frame at g
  rw [translate,←run_add] at g
  rw [Bool.xor_false] at l
  have t : run x 15 (-5)=(v.lo ^^ d) := g
  exact ⟨rails h,l,by cases e <;> simp [wrote,adjust,toggle,t]⟩

theorem restored (h : (m.issue d).Live x y v.code) (e : Bool) :
    Held (after x e) y (m.next v (wrote x e)).code := by
  have a := (Device.Live.split (d:=gate false d) (e:=Device.keys m.keys) h).1
  have b := (Device.keys m.keys).run (issued (k:=false) (d:=d) (s:=v.code) a e)
  have g := restore x 0 false e
  rw [frame_zero] at g
  rw [width,g,returned,←(written h e).2.2] at b
  exact b

theorem normal (x : Row) : after x false=frame x 11 := original x 1

end Link
end Rule30.Two.Feedback.Five.Save
