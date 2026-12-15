import Rule30.CompassGrowthCounterCompare

/-!
The absolute marker phase of a gate, plus the amount it tests,
is known modulo its whole upper-suffix period. Place the detector
reading in the gap before the very next instruction.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Stored.Compare
open Guard (slot stamp address)
open Fast.Delay (power)

theorem multiple (j : Nat) : 4*scale j=period j*(4*2^(3*(j+1))) := by
  unfold period scale
  rw [show 4*(j+1)=j+1+3*(j+1) by omega,Nat.pow_add,Nat.mul_left_comm]

variable {k : Nat} (p : Program k) (c : State k) (i : Nat)

def payload (j : Nat) (q : Label k) (m : Nat) :=
  let d := Guard.depth j-(j-level (limit k) m)
  pack (period j) (tag p q).val m d

theorem packed :
    let j := address p c i
    let z := current p c i
    absolute p c i+active p c i=period j*payload p j z.pc (total z)+endPhase j := by
  let j := address p c i
  let u := state (initial p c) i
  let h := u.field (limit k)
  let z := current p c i
  let q := save p z
  have a : Fast.Delay.Regular (program p) q u := Guard.stage p c i
  obtain ⟨_,g⟩ := a.holds
  obtain ⟨w,f0⟩ := a.canonical
  have f1 : u.width=(Fast.reference (program p) w q).bound :=
    f0.trans (Fast.measured_at _ _ _).2.symm
  have label : h.label=(tag p z.pc).val := by
    let b := Fast.offset (limit k) w (total q)
    have d := (duration (program p) (Fast.fresh b) q).2
    unfold h
    rw [Window.field,f1]
    change (header (limit k)
      (2*b+2*waitFor (program p) (Fast.origin b) (2*b) q)).label=q.pc.val
    rw [d]
  have m : h.total=total z := g.sum
  have f : level (limit k) (total z)<power u := a.result.2.1
  have e : h.prior+level (limit k) h.total=j := by
    change power u-1-level (limit k) h.total+level (limit k) h.total=power u-1
    rw [m];omega
  have r : radix (limit k) h.prior h.total=period j := by
    rw [radix,pulse,e,period,Nat.pow_succ,Nat.mul_comm]
  have d : h.ray= -(↑(Guard.depth j):Int) := by
    change Fast.Delay.ray (limit k) u=_
    rw [a.address]
    change (0:Int)-↑(Guard.depth j)=_
    omega
  have dist : h.distance=Guard.depth j-(j-level (limit k) (total z)) := by
    rw [Header.ray] at d
    rw [m] at e
    omega
  let y := payload p j z.pc (total z)
  have y0 : pack (period j) h.label h.total h.distance=y := by rw [label,m,dist];rfl
  have s := g.size
  rw [←g.tip,Header.tip,r,d,y0,selected] at s
  have b : u.width+2=2*absolute p c i := length p c i
  change (-(u.width:Int)+2*↑(period j*y))- -↑(Guard.depth j)=2*↑(active p c i)+1 ∨
    (-(u.width:Int)+2*↑(period j*y))- -↑(Guard.depth j)=2*↑(active p c i)+2 at s
  change absolute p c i+active p c i=period j*y+(Guard.depth j+1)/2
  omega

theorem calendar :
    let j := address p c i
    ∃ y, absolute p c i+active p c i=period j*y+endPhase j :=
  ⟨_,packed p c i⟩

def arrival (p : Program k) (q : Label k) (m i loss : Nat) :=
  let j := index k m i
  4*scale j+endPhase j+loss-anchor p q m

variable (loss : Nat)

def time := arrival p c.pc (total c) i loss
def shift := time p c i loss-Guard.depth (index k (total c) i)
def seed := Guard.seed p c (shift p c i loss)
def altered := Guard.altered p c (shift p c i loss) i

structure Valid : Prop where
  fixed : address p c i=slot p c i
  balance : active p c i+loss=amount p c
  test : branch (p (current p c i).pc)=true

theorem uniform {d : State k} (q : c.pc=d.pc) (m : total c=total d) :
    time p c i loss=time p d i loss ∧ shift p c i loss=shift p d i loss := by
  simp [time,shift,q,m]

variable {p c i loss}

namespace Valid

theorem target (v : Valid p c i loss) :
    let j := address p c i
    Guard.start p c+time p c i loss+active p c i=4*scale j+endPhase j := by
  have h := anchored p c
  have e := v.balance
  have f := (range p c i).2
  have b : Guard.start p c≤absolute p c i := Nat.le_add_right _ _
  rw [time,arrival,←indexed,←v.fixed]
  omega

theorem between (v : Valid p c i loss) :
    stamp p c i<shift p c i loss ∧
      shift p c i loss+Guard.depth (address p c i)=time p c i loss ∧
      time p c i loss<stamp p c (i+1) := by
  have h := v.target
  have e := (range p c i).2
  have f := separated p c i
  have b := scales (address p c i)
  unfold absolute at *
  rw [shift,←indexed,←v.fixed]
  omega

theorem wait (v : Valid p c i loss) :
    ∃ r, Guard.start p c+time p c i loss=absolute p c i+period (address p c i)*r := by
  let j := address p c i
  let m := 4*2^(3*(j+1))
  have g : 4*scale j=period j*m := multiple j
  have a : Guard.start p c+time p c i loss+active p c i=4*scale j+endPhase j := v.target
  obtain ⟨y,b⟩ := calendar p c i
  have f : absolute p c i+active p c i=period j*y+endPhase j := b
  refine ⟨m-y,?_⟩
  have l := v.between
  change Guard.start p c+time p c i loss=absolute p c i+period j*(m-y)
  rw [Nat.mul_sub]
  unfold absolute at *
  omega

end Valid

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Stored.Compare
