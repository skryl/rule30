import Rule30.DoubleRelayBobbinTrackLatchJitterTape

/-! A single strobe date suffices if the epoch is known to be one.
The unknown power of two absorbs command number, panel width, input
width, external padding and any additional binary change of units. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Jitter.Adjacent.Tape.Single
open HiddenTile.Ivy.Fifo (Word line)
open Rotor.Front.Pair.Compass
open Interval (oddPart)
open Missing (valuation)
set_option Elab.async false

def signal (v : Word) (n : Nat) := 2^n*(Queue.body v+4)

def raised (x : Nat) := decide (oddPart x%64=21 ∨ oddPart x%64=29)
def exponent (x : Nat) := valuation x-(if raised x then 1 else 3)
def number (x : Nat) := (if raised x then 2 else 8)*oddPart x-4
def unpack (x : Nat) := Interval.parse (number x) (number x)
def decode (t : Nat) := unpack (t-1)

variable {v : Word}

theorem parameters (n : Nat) (h : 3≤v.length) :
    let x := signal v n
    raised x=v.headD false ∧ exponent x=n ∧ number x=Queue.body v := by
  obtain ⟨a,b,c,w,rfl⟩ : ∃a b c w,v=a::b::c::w := by
    cases v with
    | nil => contradiction
    | cons a v =>
      cases v with
      | nil => contradiction
      | cons b v =>
        cases v with
        | nil => contradiction
        | cons c v => exact ⟨a,b,c,v,rfl⟩
  have l := Queue.twice (b::c::w)
  dsimp only
  cases a
  · let q := Queue.body (b::c::w)+1
    have o : q%2=1 := by unfold q;omega
    have e : signal (false::b::c::w) n=2^(n+3)*q := by
      rw [signal,Nat.pow_add,Nat.mul_assoc]
      exact congrArg (Nat.mul (2^n)) (by unfold q;rw [Queue.body];simp;omega)
    have z : raised (signal (false::b::c::w) n)=false := by
      rw [raised,e,Interval.normalized _ _ o,decide_eq_false_iff_not]
      unfold q
      cases b <;> cases c <;> simp [Queue.body] <;> omega
    rw [exponent,number,z,e,Missing.odd _ _ o,Interval.normalized _ _ o]
    unfold q
    simp only [Bool.false_eq_true,if_false,List.headD_cons,Queue.body,Bool.toNat_false]
    rw [true_and]
    omega
  let q := 5+4*Queue.body (b::c::w)
  have o : q%2=1 := by unfold q;omega
  have e : signal (true::b::c::w) n=2^(n+1)*q := by
    rw [signal,Nat.pow_add,Nat.mul_assoc]
    exact congrArg (Nat.mul (2^n)) (by unfold q;rw [Queue.body];simp;omega)
  have z : raised (signal (true::b::c::w) n)=true := by
    rw [raised,e,Interval.normalized _ _ o,decide_eq_true_eq]
    have := Queue.twice (c::w)
    unfold q
    cases b <;> rw [Queue.body] <;> simp <;> omega
  rw [exponent,number,z,e,Missing.odd _ _ o,Interval.normalized _ _ o]
  unfold q
  simp only [if_true,List.headD_cons,Queue.body,Bool.toNat_true]
  rw [true_and]
  omega

theorem exact (n : Nat) (h : 3≤v.length) : unpack (signal v n)=some v := by
  rw [unpack,(parameters n h).2.2]
  apply Interval.parse_body
  clear h
  induction v with
  | nil => exact Nat.zero_le _
  | cons b v ih => rw [List.length_cons,Queue.body];omega

theorem shifted (n : Nat) (h : 3≤v.length) : decode (1+signal v n)=some v := by
  rw [decode,Nat.add_sub_cancel_left,exact n h]

variable {p : CTS.Program} {w : Word}

theorem literal (live : ∀i,line p w i≠[]) (k : Nat) :
    TrackOrigin.dates p w k=1+signal (line p w k) (w.length+1+Missing.rank p+3*k) := by
  rw [TrackOrigin.date (live k),TrackOrigin.age,TrackOrigin.scale,Nat.add_comm _ 1,
    Nat.add_assoc,Nat.mul_assoc (2^(w.length+1)),←Nat.mul_add,
    Nat.add_comm ((Queue.panel p).P*_),Strobe.offset live,Missing.power,signal,
    ←Nat.mul_assoc,←Nat.mul_assoc,←Nat.pow_add,←Nat.pow_add]

theorem reading (live : ∀i,line p w i≠[]) (k : Nat) (h : 3≤(line p w k).length) :
    decode (TrackOrigin.dates p w k)=some (line p w k) := by
  rw [literal live,shifted _ h]

theorem script {n : Nat} (q : Fin n → Two.Instr (Fin n)) (x : Two.Config (Fin n)) (k : Nat) :
    decode (TrackOrigin.literalClock q x k)=some (line Script.program (Script.tape q x) k) :=
  reading (TrackOrigin.live q x) k
    (Nat.le_trans (by decide : 3≤5) (Strobe.width (Script.correct q x) k))

end Rule30.DoubleRelay.Bobbin.Track.Latch.Jitter.Adjacent.Tape.Single
