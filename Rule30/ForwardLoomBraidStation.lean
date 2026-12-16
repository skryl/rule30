import Rule30.ForwardLoomBraidTape

/-! Each stored record occupies a 31-site interval. It can be read,
executed, and replaced on that interval alone. -/
namespace Rule30.ForwardLoom.Braid.Shelf

structure Record where
  key : Key
  acc : Bool
  pin : Bool
  next : Bool

def Record.op (r : Record) := gate r.key r.next
def Record.state (r : Record) : State := ⟨r.acc,true,false,r.pin⟩
def Record.answer (r : Record) := evaluate r.key r.acc r.pin
def Record.image (r : Record) : Row := fun i =>
  if i<0 then r.op.bits.testBit (i+22).toNat else r.state.word.testBit i.toNat

structure Slot (x : Row) (j : Int) (r : Record) : Prop where
  present : r.op.Present (view x j)
  block : Block (view x j) r.state

def Tape.log (p : Tape) (a : Bool) (n : Nat) : Record :=
  ⟨p.keys n,p.acc a n,p.data n,p.data (n+1)⟩

variable {x y : Row} {r : Record} {j : Int} {p : Tape} {a : Bool} {n : Nat}

theorem Live.slot (g : Live x p a n) : Slot x (pos n) (p.log a n) := by
  have e := g.west.trans (p.loaded n)
  exact ⟨(Routing.Op.readied (certified _ _) e).1,g.block⟩

theorem Slot.same (s : Slot x j r)
    (h : ∀i, j-22≤i → i≤j+8 → y i=x i) : Slot y j r := by
  constructor
  · intro i l
    change i<22 at l
    change r.op.bits.testBit i=y (j+(-22+↑i))
    rw [h _ (by omega) (by omega)]
    exact s.present i l
  intro i l
  rw [view,h _ (by omega) (by omega)]
  exact s.block i l

theorem Slot.load (h : ∀i, j-22≤i → i≤j+8 → x i=r.image (i-j)) : Slot x j r := by
  constructor
  · intro i l
    change i<22 at l
    change r.op.bits.testBit i=x (j+(-22+↑i))
    rw [h _ (by omega) (by omega),Record.image,if_pos (by omega),
      show (j+(-22+↑i)-j+22).toNat=i by omega]
  intro i l
  rw [view,h _ (by omega) (by omega),Record.image,if_neg (by omega),
    show (j+(0+↑i)-j).toNat=i by omega]

theorem Slot.executed (s : Slot x j r) :
    Block (view (run x 12) (j-10)) ⟨r.answer,true,false,r.next⟩ := by
  have e : r.op.turn (view x j)=view (run x 12) (j-10) := by
    funext i
    change run (view x j) 12 (i+12-22)=_
    rw [view_run,view,view]
    congr 1;omega
  rw [←e]
  exact Routing.Op.act (certified r.key r.next) s.present s.block
    (table r.key r.next r.acc true r.pin)

theorem Slot.read (s : Slot x j r) :
    x (j+8)=r.acc ∧ x j=r.pin ∧ run x 12 (j-2)=r.answer ∧ run x 12 (j-10)=r.next := by
  have u := s.block.bits
  have w := s.executed.bits
  have q := congrArg State.latch w
  have b := congrArg State.pin w
  have t := congrArg State.pin u
  change run x 12 (j-10+8)=r.answer at q
  change run x 12 (j-10+0)=r.next at b
  change x (j+0)=r.pin at t
  rw [show j-10+8=j-2 by omega] at q
  rw [Int.add_zero] at b t
  exact ⟨congrArg State.latch u,t,q,b⟩

end Rule30.ForwardLoom.Braid.Shelf
