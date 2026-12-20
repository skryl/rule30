import Rule30.BobbinLogicReturnCallsAgesSplit

/-! A single normalized last word determines all active last words.
Both pending flags are obtained from the two choices at any phase
with a nonempty appendant. Zero data then visit every phase. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Ages.Seed
open HiddenTile.Ivy.Fifo (Word cursor)
open Tail
open Action (below)
set_option Elab.async false
set_option maxRecDepth 12000

variable {p : CTS.Program} {d : Tail.Plan p} {i j : Fin p.size} {e : Bool}

def activeLast (d : Tail.Plan p) (i : Fin p.size) (e : Bool) :=
  (d.active i e).test.last

def seed (d : Tail.Plan p) (i : Fin p.size) := (send 1 (activeLast d i true)).ones

def following (p : CTS.Program) (i : Fin p.size) (e b : Bool) :=
  e && (rule (p.rules i) b).isEmpty

def payloadLast (i : Fin p.size) (b : Bool) (v : Tape) :=
  let w := pushed (rule (p.rules i))
  below v (Tail.path b (Tail.cost w) (Tail.count w b))

def afterLast (i : Fin p.size) (b : Bool) (t : Tape) :=
  payloadLast (p:=p) i b (below t (idle 81))

theorem nextLast (h : Closed d) (i : Fin p.size) (e b : Bool) :
    afterLast (p:=p) i b (activeLast d i e) =
      activeLast d (Tail.advance p i) (following p i e b) := by
  have g := (h i).2 e
  have f : below (activeLast d i e) (idle 81)=(d.active i e).data.last :=
    (g.1 true).2.2
  rw [afterLast,f]
  exact (g.2 b).2.2

def startLast (j : Fin p.size) (w : Tape) (e : Bool) :=
  payloadLast (p:=p) j (!e) (below w (idle 80))

theorem firstLast (h : Closed d) (ne : p.rules j≠[]) (e : Bool) :
    startLast (p:=p) j (seed d j) e=activeLast d (Tail.advance p j) e := by
  have r := nextLast h j true (!e)
  have m : following p j true (!e)=e := by
    cases e <;> simp [following,rule,ne]
  rw [m,afterLast,show idle 81=1::idle 80 by rfl,Action.below] at r
  rw [startLast,seed]
  exact r

def travel {α : Type} (i : Fin p.size) (f : Fin p.size → α → α) (u : α) : Nat → α
  | 0 => u
  | n+1 => f (cursor p (i.val+n)) (travel i f u n)

def route {α : Type} (i j : Fin p.size) (f : Fin p.size → α → α) (u : α) :=
  travel (p:=p) i f u (p.size+j.val-i.val)

theorem reaches {α : Type} {f : Fin p.size → α → α} {g : Fin p.size → α}
    (h : ∀i,f i (g i)=g (Tail.advance p i)) :
    route (p:=p) i j f (g i)=g j := by
  have walk (n : Nat) : travel (p:=p) i f (g i) n=g (cursor p (i.val+n)) := by
    induction n with
    | zero => rw [travel,show cursor p (i.val+0)=i from Fin.ext (Nat.mod_eq_of_lt i.isLt)]
    | succ n ih => rw [travel,ih,h,Tail.next,Nat.add_assoc]
  rw [route,walk,show i.val+(p.size+j.val-i.val)=p.size+j.val by omega]
  exact congrArg g (Fin.ext (by simp only [cursor,Nat.add_mod_left,Nat.mod_eq_of_lt j.isLt]))

def lastAt (j : Fin p.size) (w : Tape) (i : Fin p.size) (e : Bool) :=
  route (p:=p) (Tail.advance p j) i (fun k => afterLast (p:=p) k false)
    (startLast (p:=p) j w e)

theorem last_eq (h : Closed d) (ne : p.rules j≠[]) (i : Fin p.size) (e : Bool) :
    lastAt (p:=p) j (seed d j) i e=activeLast d i e := by
  rw [lastAt,firstLast h ne]
  apply reaches (g:=fun k => activeLast d k e)
  intro k
  have a := nextLast h k e false
  simpa only [following,rule,Bool.false_eq_true,if_false,List.isEmpty_nil,Bool.and_true] using a

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Ages.Seed
