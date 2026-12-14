import Rule30.TransitStreamWrite
import Rule30.Ruler

/-!
Two remote command bits select an operation on two adjacent raw
data cells. At even delay this is hold, controlled NOT, or increment
modulo four. The two written data cells can serve directly as the next
command. Both the input and the output are in increasing site order.
-/
namespace Rule30.Transit.Stream
open Carrier (ray advance)
open Ruler (frame)

abbrev Pair := Bool × Bool

def cells (x : Row) (i : Int) : Pair := (x i,x (i+1))

def op (s : Nat) (r c : Pair) : Pair :=
  let b := r.1 ^^ parity s
  let d := r.2 ^^ parity s
  ((b ^^ (d && (c.1 || c.2))),d ^^ c.1)

def port (i : Int) (s : Nat) := i+↑(2*(s+2))-1

structure Ready (x : Row) (i : Int) (s : Nat) : Prop where
  pos : 0<s
  mark : x (i+2)=true
  gap : ∀ j, i+2<j → j<port i s → x j=false

variable {x : Row} {i : Int} {s : Nat}

def head (i : Int) (s : Nat) := port i s+1

theorem Ready.old (h : Ready x i s) :
    ray x s (head i s-1)=x (port i s) ∧
    ray x s (head i s)=(x (port i s) || x (port i s+1)) := by
  have e : Empty x (head i s) (s-1) := by
    intro j l r
    have := h.pos
    exact h.gap j (by unfold head port at *;omega) (by unfold head at r;omega)
  have z := e.marker
  have t := e.read
  have := h.pos
  rw [h.gap _ (by unfold head port;omega) (by unfold head;omega),
    Nat.sub_add_cancel this,Bool.false_xor,head,Int.add_sub_cancel] at z
  rw [Nat.sub_add_cancel this,head,Int.add_sub_cancel] at t
  exact ⟨by simpa [head] using z,t⟩

theorem Ready.contact (h : Ready x i s) :
    ray x (s+1) (head i s) = !(x (port i s) || x (port i s+1)) := by
  have z : ray x s (head i s-2)=true := by
    rw [hold (x:=x) (s:=s) (a:=head i s-2) (fun j l r =>
      h.gap j (by unfold head port at *;omega) (by unfold head at *;omega)),
      show head i s-2-2*↑s=i+2 by unfold head port;omega]
    exact h.mark
  rw [advance,z,h.old.1,h.old.2]
  simp [localRule]

theorem Ready.data (h : Ready x i s) :
    ray x (s+1) (head i s-2) = !(x i ^^ parity s) ∧
    ray x (s+1) (head i s-1) = !(x (i+1) ^^ parity s) := by
  constructor
  · rw [charge (x:=x) (s:=s+1) (a:=head i s-2)
      (fun j l r => h.gap j (by unfold head port at *;omega) (by unfold head at *;omega))
      (by rw [show head i s-2-2*↑(s+1)+2=i+2 by unfold head port;omega];exact h.mark),
      show head i s-2-2*↑(s+1)=i by unfold head port;omega,parity.succ]
    simp
  rw [swing (x:=x) (s:=s+1) (a:=head i s-1)
    (fun j l r => h.gap j (by unfold head port at *;omega) (by unfold head at *;omega))
    (by rw [show head i s-1-2*↑(s+1)+1=i+2 by unfold head port;omega];exact h.mark),
    show head i s-1-2*↑(s+1)=i+1 by unfold head port;omega,parity.succ]
  simp

theorem Ready.execute (h : Ready x i s) :
    cells (frame x (s+2)) i = op s (cells x i) (cells x (port i s)) := by
  have f : frame x (s+2) i=ray x (s+2) (head i s) := by
    rw [frame,ray,show head i s-↑(s+2)=i+↑(s+2) by unfold head port;omega]
  have g : frame x (s+2) (i+1)=ray x (s+2) (head i s+1) := by
    rw [frame,ray,show head i s+1-↑(s+2)=i+1+↑(s+2) by unfold head port;omega]
  rw [cells,f,g,advance x (s+1),advance x (s+1),h.data.1,h.data.2,h.contact,
    show head i s+1-2=head i s-1 by omega,show head i s+1-1=head i s by omega,h.data.2,h.contact,
    advance x s (head i s+1),show head i s+1-2=head i s-1 by omega,
    show head i s+1-1=head i s by omega,h.old.1,h.old.2]
  exact (show ∀ b d u v z : Bool,
    (localRule (!b) (!d) (!(u || v)),localRule (!d) (!(u || v)) (localRule u (u || v) z)) =
      ((b ^^ (d && (u || v))),d ^^ u) by decide) _ _ _ _ _

def perform (r c : Pair) : Pair :=
  (r.1 ^^ (r.2 && (c.1 || c.2)),r.2 ^^ c.1)

theorem Ready.even (h : Ready x i s) (e : s%2=0) :
    cells (frame x (s+2)) i = perform (cells x i) (cells x (port i s)) := by
  rw [h.execute]
  simp [op,perform,parity,e]

end Rule30.Transit.Stream
