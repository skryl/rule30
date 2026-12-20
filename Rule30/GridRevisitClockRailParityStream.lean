import Rule30.GridRevisitClockRailParityInput

/-!
An infinite stream of literal 905-ray records, read at one common
cadence. Every unread word is independent of the input, previous
choices and future words. A repeating command suffix gives the
literal corresponding spatial period on the initial row.
-/
namespace Rule30.Grid.Revisit.ClockRail.Parity.Stream
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Race Growth
open Shadow.Control
open Counter (Window)
open Guard.Stable (segment)
set_option maxHeartbeats 4400000
set_option maxRecDepth 7000

abbrev Program := Nat → Op
def program (f : Program) (j : Nat) : Tape := fun i =>
  (f (j+i/905)).bits.testBit (i%905)

def raw (o : Op) := Repeat.unscan (pulse.take 4) o.bits.testBit
def source (f : Program) (a : Bool) :=
  Rec.concat (fun i => if i=2 then a else false) 3 (Renew.adapter .flip (program f 0))

def time (j : Nat) := 4+645*j
def ray (j : Nat) := 22+905*j
def number (f : Program) (a : Bool) : Nat → Nat
  | 0 => a.toNat
  | j+1 => (f j).eval (number f a j)
def safe (f : Program) (a : Bool) (j : Nat) :=
  ∀k,k<j → (f k).ok (number f a k)

variable {f : Program} {a : Bool} {j : Nat}

theorem expose (f : Program) (j : Nat) : program f j=lay (f j) (program f (j+1)) := by
  funext i
  rw [lay,Rec.concat,program]
  split
  · rename_i h
    rw [Nat.div_eq_of_lt h,Nat.mod_eq_of_lt h,Nat.add_zero]
  · rename_i h
    rw [program,show j+1+(i-905)/905=j+i/905 by omega,show (i-905)%905=i%905 by omega]

theorem cold (f : Program) (j : Nat) :
    Repeat.unscan pulse (program f j)=program f j := by
  funext i
  induction i using Nat.strongRecOn generalizing j with
  | ind i ih =>
    rw [expose f j,lay,Guard.Stable.preserve (stable _),Rec.concat,Rec.concat]
    split
    · rfl
    exact ih (i-905) (by omega) _

theorem step (f : Program) (j : Nat) :
    program f j=page (f j) (program f (j+1)) := by
  rw [page,Guard.pad,Guard.Stable.repeatable (cold _ _)]
  exact expose _ _

theorem prepared (f : Program) (a : Bool) (j : Nat) :
    drop (source f a) (ray j)=Repeat.unscan (pulse.take 4) (program f j) := by
  induction j with
  | zero =>
    rw [show ray 0=3+19 by rfl,Rec.split,source,Rec.tail,Renew.adapter,Rec.tail]
  | succ j ih =>
    rw [show ray (j+1)=ray j+905 by unfold ray;omega,Rec.split,ih,expose f j,
      lay,Guard.Stable.unpack (Guard.Stable.part (stable _) 4),Rec.tail]

theorem literal (f : Program) (a : Bool) (j : Nat) :
    Window (source f a) (ray j) 905 (raw (f j)) := by
  intro i l
  change drop (source f a) (ray j) i=_
  rw [prepared,expose f j,lay,Guard.Stable.unpack (Guard.Stable.part (stable _) 4),
    Rec.concat,if_pos l]
  rfl

theorem common {g : Program} (a b : Bool) (h : ∀ i,f (j+i)=g (j+i)) :
    drop (source f a) (ray j)=drop (source g b) (ray j) := by
  have q : program f j=program g j := by funext i;rw [program,program,h]
  rw [prepared,prepared,q]

theorem periodic (f : Program) (a : Bool) (j p : Nat) (h : ∀i,j≤i → f (i+p)=f i) :
    Repeats (source f a) (ray j) (905*p) := by
  intro i u
  let k := (i-22)/905
  let r := (i-22)%905
  have l : r<905 := by unfold r;omega
  have z : ray k+r=i := by unfold ray at *;unfold k r;omega
  have e : ray (k+p)+r=i+905*p := by unfold ray at *;omega
  have g := literal f a (k+p) r l
  rw [e,h _ (by unfold ray at *;omega),←literal f a k r l,z] at g
  exact g

theorem loop (h : safe f a j) :
    Active (steps (source f a) (time j)) (ray j) (number f a j) (program f j) := by
  induction j with
  | zero =>
    have d : drop (source f a) (2+1)=Renew.adapter .flip (program f 0) := Rec.tail _ _ _
    obtain ⟨u,t⟩ := Renew.release (by decide) d
    rw [show source f a 2=a by rfl] at u
    rw [number]
    cases a <;> exact ⟨by decide,u,t⟩
  | succ j ih =>
    have q := ih fun i l => h i (by omega)
    rw [step f j] at q
    rw [show time (j+1)=time j+645 by unfold time;omega,
      show ray (j+1)=ray j+905 by unfold ray;omega,steps_add,number]
    exact Parity.next q (h j (by omega))

end Rule30.Grid.Revisit.ClockRail.Parity.Stream
