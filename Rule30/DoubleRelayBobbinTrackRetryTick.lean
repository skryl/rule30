import Rule30.DoubleRelayBobbinTrackRetryTickClock

/-! A contact uses just the current tick and a single observed bit.
It names exactly one successor contact and specifies whether to stay
put for one of the intervening ticks. No previous bit, ray number,
or data register is passed to the next invocation. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Retry.Tick
open Rotor.Front.Pair.Compass
open Rail (unit unit_pos)
open Rail.Seek (Memory Output)
set_option Elab.async false

structure Action where
  date : Nat
  hold : Bool
  report : Output
  deriving DecidableEq, Repr

variable (p : CTS.Program)

def width (t : Nat) (u : Memory) :=
  max (bits t) ((6*u.value+5+unit p (u.rank+2)).log2)+1

def Fits (m : Nat) (u : Memory) := 6*u.value+5<2^m ∧ unit p (u.rank+2)<2^m

def phase (u : Memory) := Rail.Seek.phase p u.value u.channel%unit p (u.rank+1)

def early (m : Nat) (u : Memory) := issue m false (code u false) (phase p u)

def late (m : Nat) (u : Memory) (x : Bool) :=
  issue m true (code u x) (phase p u+unit p u.rank)

def schedule (t : Nat) (u : Memory) := early p (width p t u) u

def initial := schedule p 0 ⟨0,none⟩

def react (t : Nat) (b : Bool) : Action :=
  let u := read (field t)
  if last t then
    let (o,v) := Rail.Seek.Hold.accept p u (saved (field t)) b
    ⟨schedule p t v,true,o⟩
  else ⟨late p (bits t) u b,false,none⟩

theorem fits (t : Nat) (u : Memory) : Fits p (width p t u) u := by
  have h := Nat.lt_of_lt_of_le
    (Nat.lt_log2_self (n:=6*u.value+5+unit p (u.rank+2)))
    (Nat.pow_le_pow_right (by decide : 0<2)
      (show (6*u.value+5+unit p (u.rank+2)).log2+1≤width p t u by unfold width;omega))
  unfold Fits;omega

theorem later (t : Nat) (u : Memory) : t<schedule p t u := by
  have b : t.log2+1≤2*width p t u := by unfold width bits;omega
  have a := Nat.lt_of_lt_of_le (Nat.lt_log2_self (n:=t))
    (Nat.pow_le_pow_right (by decide : 0<2) b)
  exact Nat.lt_of_lt_of_le a (lower (width p t u) false (code u false) (phase p u))

variable {p} {m : Nat} {u : Memory}

theorem twice (p : CTS.Program) (i : Nat) : unit p (i+1)=2*unit p i := by
  rw [unit,unit,Nat.pow_succ',Nat.mul_left_comm]

theorem small (h : Fits p m u) :
    phase p u<2^m ∧ phase p u+unit p u.rank<2^m := by
  have x : phase p u<unit p (u.rank+1) := Nat.mod_lt _ (unit_pos ..)
  have y := h.2
  rw [twice] at x
  rw [twice,twice] at y
  omega

theorem period (h : Fits p m u) : unit p (u.rank+1)∣2^m := by
  have y := h.2
  rw [twice,unit,Rail.width,←Nat.pow_add] at y
  rw [unit,Rail.width,←Nat.pow_add]
  apply Nat.pow_dvd_pow
  apply Nat.le_of_not_gt
  intro e
  have := Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_of_lt e)
  omega

theorem respond (h : Fits p m u) (x : Bool) :
    react p (early p m u) x=⟨late p m u x,false,none⟩ := by
  obtain ⟨a,b,c⟩ := extract false (Nat.lt_of_le_of_lt (code_le u false) h.1) (small h).1
  simp only [react,early,a,b,c,(recover u false).1,Bool.false_eq_true,if_false]

theorem commit (h : Fits p m u) (x y : Bool) :
    react p (late p m u x) y=
      let (o,v) := Rail.Seek.Hold.accept p u x y
      ⟨schedule p (late p m u x) v,true,o⟩ := by
  obtain ⟨_,b,c⟩ := extract true (Nat.lt_of_le_of_lt (code_le u x) h.1) (small h).2
  simp only [react,late,b,c,(recover u x).1,(recover u x).2,if_true]

theorem ordered (h : Fits p m u) (x : Bool) : early p m u<late p m u x :=
  Nat.lt_of_lt_of_le (upper false (Nat.lt_of_le_of_lt (code_le u false) h.1)
    (small h).1) (lower _ true _ _)

theorem choice (p : CTS.Program) (m : Nat) (u : Memory) :
    late p m u true=late p m u false+2^m := by
  simp only [late,issue,code,Bool.toNat_true,Bool.toNat_false,Nat.add_zero]
  rw [Nat.add_right_comm (6*u.value+2*tag u.pending) 1,Nat.mul_succ]
  omega

end Rule30.DoubleRelay.Bobbin.Track.Retry.Tick
