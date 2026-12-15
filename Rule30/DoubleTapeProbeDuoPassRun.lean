import Rule30.DoubleTapeProbeDuoPassTime

/-! The entire program samples a single fixed seed orbit, with no
changes between visits. Visit dates are chosen externally from the
live program, row and capacities. A cubic bound includes loading. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Counter.Drive.Octet.Mirror.Duo
set_option Elab.async false

namespace Pass
variable {Q : Type} {c : Two.Config Q} {p : Q → Two.Instr Q}

def beginAt (c : Two.Config Q) := c.x+radix (bits (c.x/8))*c.y
def date (p : Q → Two.Instr Q) (c : Two.Config Q) : Nat → Nat
  | 0 => beginAt c
  | n+1 =>
    let u := execute p c n
    date p c n+delay u.data (p u.pc)

theorem start.pin (t : Nat) : Mirror.pin (Mirror.start t)=true :=
  ((init.valid true).same t).trans (init.pin true)

theorem invariant (p : Q → Two.Instr Q) (c : Two.Config Q) (n : Nat) :
    Within (execute p c n) (iterateSource (Two.step p) c n) (c.x+c.y+n) ∧
    (execute p c n).data.mem=Mirror.start (date p c n) := by
  induction n with
  | zero => exact ⟨Within.ready c,rfl⟩
  | succ n ih =>
    let u := execute p c n
    have a : pin u.data.mem=true := by rw [show u.data.mem=_ from ih.2,start.pin]
    have b := ih.1
    rw [show execute p c (n+1)=act p u from successor ..,successor,
      show c.x+c.y+n.succ=c.x+c.y+n+1 from rfl]
    refine ⟨⟨transfer b.spec a p,b.sized.step p,limit b (p u.pc)⟩,?_⟩
    change (command u.data (p u.pc)).mem=_
    rw [passage b.spec.2.valid a _,date,Mirror.start,advance.add]
    exact congrArg (fun z => advance z (delay u.data (p u.pc))) ih.2

theorem rate (p : Q → Two.Instr Q) (c : Two.Config Q) (n : Nat) :
    let B := c.x+c.y+n
    date p c n<date p c (n+1) ∧
    date p c (n+1)≤date p c n+9*((2*B+8)*(2*B+1)) := by
  let u := execute p c n
  have h := delay.cost u.data (p u.pc)
  have a := (invariant p c n).1.limit.capacity
  have b : 8≤capacity u.data := radix.min _
  change capacity u.data≤_ at a
  change date p c n<date p c n+delay u.data (p u.pc) ∧
    date p c n+delay u.data (p u.pc)≤date p c n+9*((2*(c.x+c.y+n)+8)*(2*(c.x+c.y+n)+1))
  omega

theorem extent (p : Q → Two.Instr Q) (c : Two.Config Q) (n : Nat) :
    let B := c.x+c.y+n
    date p c n≤(9*n+1)*((2*B+8)*(2*B+1)) := by
  induction n with
  | zero =>
    have e := Within.ready c
    have h : beginAt c<capacity (encode c).data :=
      fits _ e.spec.2.small e.spec.2.short
    have q := Nat.lt_of_lt_of_le h e.limit.capacity
    simp only [date,Nat.add_zero,Nat.mul_zero,Nat.zero_add,Nat.one_mul]
    exact Nat.le_of_lt q
  | succ n ih =>
    dsimp only at ih ⊢
    have r := (rate p c n).2
    have g : (2*(c.x+c.y+n)+8)*(2*(c.x+c.y+n)+1)≤
        (2*(c.x+c.y+n.succ)+8)*(2*(c.x+c.y+n.succ)+1) :=
      Nat.mul_le_mul (by omega) (by omega)
    have q := Nat.mul_le_mul_left (9*n+1) g
    rw [show 9*n.succ+1=9*n+1+9 by omega,Nat.add_mul]
    exact Nat.le_trans r (Nat.add_le_add (Nat.le_trans ih q) (Nat.mul_le_mul_left 9 g))

theorem simulate (p : Q → Two.Instr Q) (c : Two.Config Q) (n : Nat) :
    let u := execute p c n
    let v := iterateSource (Two.step p) c n
    let t := 256*date p c n
    Matches u v ∧
    (∀ j : Int, u.data.mem.cells j=run (init true).cells t (j+t)) ∧
    (isXZero u.data=true ↔ v.x=0) ∧ (isYZero u.data=true ↔ v.y=0) ∧
    (p u.pc=.halt ↔ Two.stopped p v) := by
  have g := invariant p c n
  have h := g.1.spec
  dsimp only
  refine ⟨h,?_,h.2.xzero,h.2.yzero,by rw [h.1];rfl⟩
  intro j
  rw [g.2]
  rfl

end Pass

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Counter.Drive.Octet.Mirror.Duo
