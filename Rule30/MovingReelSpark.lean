import Rule30.MovingReelWeaveFamily

/-!
A Bobbin threshold register. Five 2s survive a low and become five
1s on the first high. Five 1s survive a low and are replaced by five
3s on the next high. The following sweep consumes the generated 3s.
-/
namespace Rule30.MovingReel.Spark
open ForwardLoom.Bobbin.Fifo
open ForwardLoom.Bobbin.Fifo.Depth (lift digits decode tags tail)
open HiddenTile.Ivy.Fifo (Word)
open Weave (frame)

def lead (b : Bool) := List.replicate b.toNat true
def cap (b : Bool) := List.replicate (5-b.toNat) true
def left : Word → Word
  | [] => []
  | b::u => lift (lift (left u))++lead b
def right : Word → Word
  | [] => []
  | b::u => cap b++lift (lift (right u))
def input (u : Word) := load (tags (left u)++(Duo.supply true++(tags (right u)++tail)))
def digit (armed : Bool) : Digit := if armed then 1 else 2
def value (armed b : Bool) : Digit := if armed then (if b then 3 else 2) else (if b then 2 else 1)
def block (alive : Bool) (r : Digit) : Tape := if alive then Duo.five r else []
def state (u : Word) (armed alive : Bool) :=
  frame (left u) (right u) (block alive (digit armed))
def middle (u : Word) (armed b alive : Bool) :=
  frame (lift (left u)) (lift (right u)) (block alive (value armed b))

theorem install (u : Word) : turns (scan 0 (input u)) 2=state u false true := by
  rw [input,transduction,Bead.transport,count.append,Duo.loadSlots,Bead.transport]
  change pre _ (pre _ (pre _ ⟨0,[]⟩))=_
  simp only [pre,List.append_nil]
  rfl

def bodyAt (b : Bool) (m : Tape) := digits (lead b)++(m++digits (cap b))

theorem issue (u : Word) (armed b alive : Bool) :
    turn (state (b::u) armed alive)=middle u armed b alive := by
  have h : send 0 (bodyAt b (block alive (digit armed)))=⟨0,block alive (value armed b)⟩ := by
    cases armed <;> cases b <;> cases alive <;> rfl
  have join (x y : Word) : digits (x++y)=digits x++digits y := by simp [digits]
  change send 0 (digits (left (b::u))++(block alive (digit armed)++digits (right (b::u))))=_
  rw [left,right,join,join,List.append_assoc,←List.append_assoc (block _ _),
    ←List.append_assoc (digits (lead _)),←bodyAt,send.append,(decode _).1,
    send.append,h,(decode _).1]
  rfl

theorem consume (u : Word) (armed b alive : Bool) :
    turn (middle u armed b alive)=state u (armed || b) (alive && !(armed && b)) := by
  have h : send 0 (block alive (value armed b))=
      ⟨0,block (alive && !(armed && b)) (digit (armed || b))⟩ := by
    cases armed <;> cases b <;> cases alive <;> rfl
  change send 0 (digits (lift (left u))++(block alive (value armed b)++digits (lift (right u))))=_
  rw [send.append,(decode _).1,send.append,h,(decode _).1]
  rfl

theorem pair (u : Word) (armed b alive : Bool) :
    turns (state (b::u) armed alive) 2=state u (armed || b) (alive && !(armed && b)) := by
  rw [turns,turns,turns,issue,consume]

theorem alternates (n : Nat) (armed : Bool) :
    ∃b,turns (state [] armed true) n=⟨0,Duo.five (Duo.digit b)⟩ := by
  induction n with
  | zero => exact ⟨!armed,by cases armed <;> rfl⟩
  | succ n ih =>
    obtain ⟨b,e⟩ := ih
    rw [turns,e]
    exact ⟨!b,Duo.toggle _⟩

theorem drains_iff (u : Word) (armed alive : Bool) :
    drains (state u armed alive) ↔ alive=false ∨ 2≤armed.toNat+u.count true := by
  induction u generalizing armed alive with
  | nil =>
    cases alive
    · exact iff_of_true ⟨0,rfl⟩ (.inl rfl)
    refine iff_of_false ?_ (by cases armed <;> decide)
    rintro ⟨n,e⟩
    obtain ⟨_,g⟩ := alternates n armed
    rw [g] at e
    contradiction
  | cons b u ih =>
    rw [Depth.drop _ 2,pair,ih,List.count_cons]
    cases armed <;> cases b <;> cases alive <;> simp [Bool.toNat] <;> try omega
    rw [←List.count_pos_iff];omega

theorem outcome (u : Word) : Depth.stops (input u) ↔ 2≤u.count true := by
  rw [Depth.stops,halt,Depth.drop _ 2,install,drains_iff]
  simp

end Rule30.MovingReel.Spark
