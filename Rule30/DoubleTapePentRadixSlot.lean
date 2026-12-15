import Rule30.DoubleTapePentRadixPass

/-!
Move a returned digit into the west, or operand, site of a new
Radix contact. Both choices of data give the same separator, high
east input, guard, and lower tape. Nothing farther east is needed.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Radix.Intake
open Two.Feedback Control Routing Routing.Op Rule30.Packet
set_option Elab.async false

def phase (b : Bool) : State := if b then 4 else 0
def guide : Op := ⟨9,15,15732,9⟩
def form (b : Bool) := if b then 12 else 13
def code (b : Bool) := if b then 88362 else 350506
def codes (b : Bool) := [code b,370028]
def before (y : Row) := shift (Dense.load (codes true) y) (-1)
def make (y : Row) := guide.load (before y)
def dock (x : Row) := shift (guide.turn (shift x (-2))) 1

structure Slot (x y : Row) (b : Bool) : Prop where
  lower : ∀ j < -1, x j=Dense.load (codes true) y j
  operand : x (-1)=(!b)
  separator : x 0=false
  east : x 1=true
  guard : x 2=true

theorem secure : guide.Safe := by constructor <;> decide +kernel

private def headBits (b : Bool) (r : Fin 4) := 2+b.toNat+4*r.val

private theorem convert (b : Bool) (r : Fin 4) :
    ∀ i : Fin (2^guide.reach), guide.gate 4 (headBits b r) (form b) i.val=true := by
  decide +revert +kernel

variable {x y z : Row} {b v : Bool} {n : Nat}

private theorem openHead (h : Rewrite.Signal x b) :
    ∃ r : Fin 4, Has (shift x (-2)) 0 4 (headBits b r) := by
  obtain ⟨a,c⟩ := h
  refine ⟨⟨(x 0).toNat+2*(x 1).toNat,by cases x 0 <;> cases x 1 <;> decide⟩,?_⟩
  intro i hi
  rcases (by omega : i=0 ∨ i=1 ∨ i=2 ∨ i=3) with rfl|rfl|rfl|rfl
  · change _=x (-2)
    rw [a];cases b <;> cases x 0 <;> cases x 1 <;> rfl
  · change _=x (-1)
    rw [c];cases b <;> cases x 0 <;> cases x 1 <;> rfl
  · change _=x 0
    cases b <;> cases x 0 <;> cases x 1 <;> rfl
  change _=x 1
  cases b <;> cases x 0 <;> cases x 1 <;> rfl

theorem formed (l : Down x (make y)) (h : Rewrite.Signal x b) : Slot (dock x) y b := by
  obtain ⟨f,g⟩ := readied (y:=before y) secure l
  obtain ⟨r,a⟩ := openHead h
  have p := Routing.Op.act secure f a (convert b r)
  have t : ∀ i : Nat, i<4 → dock x (↑i-1)=(form b).testBit i := by
    intro i hi
    rw [dock,shift,show (i:Int)-1+1=0+i by omega]
    exact (p i hi).symm
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro j hj
    rw [dock,shift,g _ (by omega),before,shift,show j+1+ -1=j by omega]
  · exact (t 0 (by decide)).trans (by cases b <;> rfl)
  · exact (t 1 (by decide)).trans (by cases b <;> rfl)
  · exact (t 2 (by decide)).trans (by cases b <;> rfl)
  exact (t 3 (by decide)).trans (by cases b <;> rfl)

/-- The same read rule as the Radix contact, now with a fixed
east input and a live west operand. -/
theorem Slot.read (s : Slot x y b) : run x 1 0=b := by
  change (x (-1) ^^ (x 0 || x 1))=b
  rw [s.operand,s.separator,s.east];cases b <;> rfl

theorem Slot.accept (s : Slot x y b) (e : ∀ i≤2, i≠ -1 → z i=x i)
    (w : z (-1)=(!v)) : Slot z y v :=
  ⟨fun i h => (e i (by omega) (by omega)).trans (s.lower i h),w,
   (e 0 (by decide) (by decide)).trans s.separator,
   (e 1 (by decide) (by decide)).trans s.east,
   (e 2 (by decide) (by decide)).trans s.guard⟩

theorem Slot.edit (s : Slot x y b) : Slot (Recurrent.toggle x (-1)) y (!b) := by
  apply s.accept (z:=Recurrent.toggle x (-1)) (fun _ _ h => if_neg h)
  rw [Recurrent.toggle,if_pos rfl,s.operand]

theorem safe (b : Bool) : (codes b).all Dense.safe=true := by decide +revert +kernel

private theorem valid (b : Bool) : (Dense.cmd (code b)).Safe := by
  have e := safe b
  rw [codes,List.all_cons,Bool.and_eq_true] at e
  exact Dense.shielded e.1

private theorem protect : (Contact.short (code true)).Safe := by constructor <;> decide +kernel

theorem Slot.command (s : Slot x y b) : LeftEq x (Dense.load (codes b) y) := by
  apply Contact.restored (q:=code true) (r:=code b) (y:=Dense.load [370028] y)
    protect (valid true) (valid b) (by cases b <;> decide) s.lower
  rw [s.operand];cases b <;> rfl

private def plan (b : Bool) : Dense.Steps :=
  if b then [(4,"1311331"),(8,"33331")] else [(6,"13333"),(8,"33331")]

private theorem checked (b : Bool) :
    Five.check (encode (phase b)) (codes b) (plan b) 3 6=true := by decide +revert +kernel

theorem Slot.answer (s : Slot x y b) :
    Five.Held (Recurrent.frame x 2) y (encode (phase b)) := by
  have a : Has x 0 3 6 := by
    intro i hi
    rcases (by omega : i=0 ∨ i=1 ∨ i=2) with rfl|rfl|rfl
    · exact s.separator.symm
    · exact s.east.symm
    exact s.guard.symm
  exact Five.run_all (qs:=codes b) (ps:=plan b) (s:=encode (phase b))
    (safe b) s.command a (checked b)

theorem make.pins (h : Pins x n y) : Pins (make x) (52+n) (make y) := by
  have c := Dense.pins (safe true) h
  have a : Pins (before x) (37+n) (before y) := by
    intro i lo hi
    exact c (i+ -1) (by change -(↑(19*2+n:Nat):Int)≤_;omega) (by omega)
  rw [show 52+n=guide.width+(37+n) by change 52+n=15+(37+n);omega]
  exact Routing.Op.preserve secure a

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Radix.Intake
