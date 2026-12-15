import Rule30.DoubleTapeDispatchPhysical

/-! A two-phase operation tape supplies the low clock bit. The
high bit is the register's circulating carry. The next B sum is
the actual overflow of the combined modulo-four increment. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Wave.Dispatch.Loop
open Ruler
open Two.Feedback.Five
set_option Elab.async false

def clock (i : Nat) := decide (i%2=1)
def alternating (i : Nat) := (clock i,clock i)
def low (x : Row) := due (later x 608) 0
def nextLow (x : Row) := enableA (frame (issue x) 7) 0
def nextHigh (x : Row) := copied x (low x)
def overflow (x : Row) := second (frame (frame (issue x) 7) 8) (-16)
def count (x : Row) := (low x).toNat+2*(x 0).toNat
def station (x : Row) (t i : Nat) := visit alternating x t i
def flag (x : Row) (t i : Nat) :=
  !run x (t+time alternating i+5391) (1+position alternating i-5103)

theorem alternating.periodic (i : Nat) : alternating (i+2)=alternating i := by
  rw [alternating,alternating,clock,clock,show (i+2)%2=i%2 by omega]

theorem clock.next (i : Nat) : clock (i+1)=(!clock i) := by
  apply Bool.eq_iff_iff.mpr
  simp [clock]
  omega

variable {x : Row} {c : Bool} {t : Nat}

theorem Round.written (h : Round x c) :
    low x=c ∧ nextLow x=(!c) ∧ nextHigh x=(x 0 ^^ c) ∧ overflow x=(x 0 && c) := by
  have l : low x=c := h.1.2.2.2.2.1
  obtain ⟨_,b,u,v,_,w,_⟩ := h.2.1.1.1
  refine ⟨l,u,?_,?_⟩
  · rw [nextHigh,l,copied,h.2.1.2.1]
  rw [overflow,show (-16:Int)=0-16 by omega,w,rightBit]
  cases c <;> cases x 0 <;> decide

theorem flag.physical (x : Row) (t i : Nat) : overflow (station x t i)=flag x t i := by
  rw [overflow,second,←Ruler.add,station,visit,issue.time,moved,move,shift,frame,←run_add,
    ←run_add,flag]
  rw [show t+time alternating i+5376+(7+8)=t+time alternating i+5391 by omega,
    show (-16:Int)+274+(1+position alternating i+↑(5376:Nat)-↑(10752:Nat))+↑(7+8:Nat)=
      1+position alternating i-5103 by omega]

theorem Started.increment (h : Started alternating x t) (i : Nat) :
    let z := station x t i
    let y := station x t (i+1)
    low z=clock i ∧ low y=nextLow z ∧ y 0=nextHigh z ∧
    flag x t i=(z 0 && low z) ∧ count y+4*(flag x t i).toNat=count z+1 := by
  obtain ⟨r,_,w,_⟩ := h.forever i
  obtain ⟨a,b,u,v⟩ := r.written
  have e := (h.forever (i+1)).1.written.1
  dsimp only [alternating] at a b u v e w
  dsimp only [station]
  rw [←flag.physical,station,v,e,clock.next,b,u,w,a,count,count,e,clock.next,w,a]
  cases clock i <;> cases visit alternating x t i 0 <;> decide

theorem Started.count (h : Started alternating x t) (i : Nat) :
    Loop.count (station x t i)=(2*(focus x t 0).toNat+i)%4 := by
  induction i with
  | zero =>
    have e : station x t 0=focus x t := by
      rw [station,visit,position,show time alternating 0=0 by rfl,
        show size alternating 0=0 by rfl]
      simp [focus]
    rw [Loop.count,(h.increment 0).1,e]
    cases focus x t 0 <;> decide
  | succ i ih =>
    have s := (h.increment i).2.2.2.2
    have small : Loop.count (station x t (i+1))<4 := by
      unfold Loop.count
      have := Bool.toNat_le (low (station x t (i+1)))
      have := Bool.toNat_le (station x t (i+1) 0)
      omega
    omega

theorem Started.signal (h : Started alternating x t) (n : Nat) :
    flag x t (4*n+1)=focus x t 0 := by
  have v := (h.increment (4*n+1)).2.2.2.2
  have a := h.count (4*n+1)
  have b := h.count (4*n+1+1)
  cases e : focus x t 0 <;> cases u : flag x t (4*n+1) <;>
    simp only [e,u,Bool.toNat_false,Bool.toNat_true] at v a b <;> first | rfl | omega

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Wave.Dispatch.Loop
