import Rule30.ForwardLoomBraidRun

/-! A differential change of one old physical cell persists at a raw
tap, independently of every later mask. A complete initial row also
exists for each requested sequence of later arrivals. -/
namespace Rule30.ForwardLoom.Braid

def latch (x : Row) (k : Nat) := frame x k 8
def differences (s : Program) : Program := fun k => s k ^^ s (k+1)
def edit (x : Row) (i : Int) (b : Bool) : Row := fun j => if i=j then b else x j
def counterpart (x : Row) := edit x 7 (!x 7)

variable {x y : Row} {p : Program} {n : Nat} {s : State}

theorem Station.transition (g : Station x p n) (k : Nat) :
    read (frame x (k+1))=(read (frame x k)).tick (p (n+k)) := by
  obtain ⟨s,h⟩ := (g.after k).block
  rw [add,h.bits]
  exact (action (g.after k).base h).2.bits

theorem Station.admit (g : Station x p n) (k : Nat) :
    pin x (k+1)=(pin x k ^^ p (n+k)) :=
  congrArg State.pin (g.transition k)

theorem Station.slots (g : Station x p n) (k : Nat) :
    read (frame x (k+2))=⟨latch x (k+2),pin x k,pin x (k+1),pin x (k+2)⟩ := by
  change _ = State.mk (read (frame x (k+2))).latch _ _ (read (frame x (k+2))).pin
  rw [g.transition (k+1),g.transition k,g.admit]
  rfl

theorem Station.accumulate (g : Station x p n) (k : Nat) :
    latch x (k+3)=(latch x (k+2) ^^ ((!pin x k) && pin x (k+1))) := by
  change (read (frame x (k+3))).latch=_
  rw [g.transition (k+2),g.slots]
  rfl

theorem initial (p : Program) (s : State) : read (frame (board p s) 0)=s := by
  rw [first]
  have h : Block (board p s) s := by
    intro i _
    simp [board,show ¬((i:Int)<0) by omega]
  exact h.bits

theorem independent (s : Program) (d a b : Bool) (k : Nat) :
    pin (board (differences s) ⟨d,a,b,s 0⟩) k=s k := by
  induction k with
  | zero => exact congrArg State.pin (initial (differences s) ⟨d,a,b,s 0⟩)
  | succ k ih =>
    rw [(start _ _).admit,ih,differences,Nat.zero_add]
    exact (by decide : ∀a b : Bool,(a ^^ (a ^^ b))=b) _ _

theorem Station.samePins (a : Station x p n) (b : Station y p n)
    (e : x 0=y 0) (k : Nat) : pin x k=pin y k := by
  induction k with
  | zero => rw [pin,pin,first,first,e]
  | succ k ih => rw [a.admit,b.admit,ih]

theorem Station.hold (a : Station x p n) (b : Station y p n)
    (u : (read x).old=(read y).old) (v : (read x).mid=(read y).mid)
    (w : x 0=y 0) (k : Nat) : (latch x k ^^ latch y k)=(x 8 ^^ y 8) := by
  have z (t : Nat) :
      (read (frame x t)).old=(read (frame y t)).old ∧
      (read (frame x t)).mid=(read (frame y t)).mid := by
    induction t with
    | zero => rw [first,first];exact ⟨u,v⟩
    | succ t ih =>
      rw [a.transition,b.transition]
      exact ⟨ih.2,a.samePins b w t⟩
  induction k with
  | zero => rw [latch,latch,first,first]
  | succ k ih =>
    change ((read (frame x (k+1))).latch ^^ (read (frame y (k+1))).latch)=_
    rw [a.transition,b.transition,State.tick,State.tick,(z k).1,(z k).2]
    exact ((by decide : ∀A B C : Bool,((A ^^ C) ^^ (B ^^ C))=(A ^^ B)) _ _ _).trans ih

theorem Block.changed {a b : Bool} (h : Block x ⟨false,a,true,b⟩) :
    Block (counterpart x) ⟨false,!a,true,b⟩ := by
  have e : ∀A B : Bool, ∀i : Fin 9,
      (State.word ⟨false,!A,true,B⟩).testBit i.val=
        if i.val=7 then !(State.word ⟨false,A,true,B⟩).testBit i.val
        else (State.word ⟨false,A,true,B⟩).testBit i.val := by decide +kernel
  intro i l
  have z := e a b ⟨i,l⟩
  simp only at z
  rw [z,h i l,counterpart,edit]
  split <;> split <;> first | rfl | omega | congr 2 <;> omega

theorem Station.remember (g : Station x p n) {a b : Bool}
    (h : Block x ⟨false,a,true,b⟩) :
    Station (counterpart x) p n ∧ ∀k : Nat,
      pin (counterpart x) k=pin x k ∧
      latch (counterpart x) (k+1)=(!latch x (k+1)) := by
  have r : Station (counterpart x) p n :=
    ⟨fun i l => (if_neg (show (7:Int)≠i by omega)).trans (g.base i l),_,h.changed⟩
  have z := (action g.base h).2.bits
  have t := (action r.base h.changed).2.bits
  refine ⟨r,fun k => ⟨r.samePins g (by simp [counterpart,edit]) k,?_⟩⟩
  rw [latch,latch,Nat.add_comm k,add,add]
  have e := r.next.hold g.next (by rw [z,t];rfl) (by rw [z,t];rfl)
    (by change (read (frame (counterpart x) 1)).pin=(read (frame x 1)).pin;rw [t,z];rfl) k
  have d : (frame (counterpart x) 1 8 ^^ frame x 1 8)=true := by
    change ((read (frame (counterpart x) 1)).latch ^^ (read (frame x 1)).latch)=true
    rw [z,t]
    cases a <;> rfl
  exact (by decide : ∀u v : Bool,(u ^^ v)=true → u=(!v)) _ _ (e.trans d)

end Rule30.ForwardLoom.Braid
