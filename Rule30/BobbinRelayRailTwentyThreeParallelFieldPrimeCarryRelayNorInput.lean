import Rule30.BobbinRelayRailTwentyThreeParallelFieldPrimeCarryRelayNorOrbit

/-!
A weighted formula prefix selects a point in the NOR chain. Its state
there is the fold of the data word up to the selected address.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

namespace Field.Pair.Prime.SixPulse.Command.Nor.Initial
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Rule30.Complexity
open Positive (Plan Pin)
open Command.Start (lookup)

variable {α : Type}

def pad (u : Tally.Program α) := (23*(29+Tally.fee (Tally.code u)))%54
def base (u : Tally.Program α) := Setup.base u (pad u)
def count (a : α → Bool) (u : Tally.Program α) := base u+Tally.total a u
def wall (u : Tally.Program α) := Setup.wall u (pad u)
def left (u : Tally.Program α) (p : Plan α) := wall u+1092*(base u/27+p.length)

def pin (u : Tally.Program α) (p : Plan α) (i : Nat) :=
  if i<base u/27 then Pin.z else lookup p (i-base u/27)

def data (a : α → Bool) (u : Tally.Program α) (p : Plan α) : Tape :=
  fun i => Positive.load a (pin u p i)

def seed (a : α → Bool) (u : Tally.Program α) (p : Plan α) :=
  Setup.seed a u (pad u) (stream (data a u p) 0)

def board (a : α → Bool) (u : Tally.Program α) (p : Plan α) :=
  RingScan.row (steps (seed a u p) 2)

def state (a : α → Bool) (p : Plan α) (j : Nat) :=
  acc (fun i => Positive.load a (lookup p i)) 0 false j

theorem state_succ (a : α → Bool) (p : Plan α) (j : Nat) :
    state a p (j+1)=nextBit (state a p j) (Positive.load a (lookup p j)) := by
  unfold state
  rw [acc,Nat.zero_add]

theorem room (u : Tally.Program α) : 2≤wall u := by unfold wall Setup.wall;omega

theorem fixed (u : Tally.Program α) :
    base u%54=0 ∧ 54≤base u := by
  unfold base Setup.base pad
  omega

theorem align (a : α → Bool) (u : Tally.Program α) :
    count a u/27=base u/27+Tally.total a u/27 ∧
    count a u%27=Tally.total a u%27 := by
  have e := fixed u
  unfold count
  omega

theorem source (a : α → Bool) (u : Tally.Program α) (p : Plan α) (j : Nat) :
    data a u p (base u/27+j)=Positive.load a (lookup p j) := by
  rw [data,pin,if_neg (by omega),Nat.add_sub_cancel_left]

theorem selected (a : α → Bool) (u : Tally.Program α) (p : Plan α) (j : Nat) :
    data a u p (count a u/27+j)=Positive.load a (lookup p (Tally.total a u/27+j)) := by
  rw [(align a u).1,Nat.add_assoc,source]

theorem outside (a : α → Bool) (u : Tally.Program α) (p : Plan α) (i : Nat)
    (h : base u/27+p.length≤i) : data a u p i=false := by
  rw [data,pin,if_neg (by omega),lookup,List.getElem?_eq_none (by omega)]
  rfl

theorem prelude (a : α → Bool) (u : Tally.Program α) (p : Plan α) :
    acc (data a u p) 0 false (base u/27)=false := by
  have h (i : Nat) (l : i≤base u/27) : acc (data a u p) 0 false i=parity i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have d : data a u p (0+i)=false := by rw [data,pin,if_pos (by omega)];rfl
      rw [acc,ih (by omega),d,truth,Bool.or_false]
      simpa [phase] using (phase_succ false i).symm
  have f := fixed u
  rw [h _ (by omega),parity,decide_eq_false (by omega)]

theorem leading (a : α → Bool) (u : Tally.Program α) (p : Plan α) (j : Nat) :
    acc (data a u p) 0 false (base u/27+j)=state a p j := by
  induction j with
  | zero => exact prelude a u p
  | succ j ih =>
    rw [←Nat.add_assoc,acc,Nat.zero_add,ih,source,state_succ]

theorem suffix (a : α → Bool) (u : Tally.Program α) (p : Plan α) (j : Nat) :
    acc (data a u p) (count a u/27) (state a p (Tally.total a u/27)) j=
      state a p (Tally.total a u/27+j) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [acc,ih,selected,←Nat.add_assoc,state_succ]

theorem raw (a : α → Bool) (u : Tally.Program α) (p : Plan α) :
    Waiting (seed a u p) (wall u) (count a u) false (data a u p) 0 := by
  obtain ⟨h,m,d⟩ := Setup.launch a u (pad u) (stream (data a u p) 0)
  exact ⟨h,m,d⟩

def origin (a : α → Bool) (u : Tally.Program α) := tick (count a u)-2
def site (a : α → Bool) (u : Tally.Program α) : Int := 12*↑(Tally.total a u%27:Nat)-↑(wall u)-2

theorem budget (a : α → Bool) (u : Tally.Program α) (p : Plan α) :
    left u p≤22842+43759*Tally.work u+1092*p.length ∧
    origin a u≤16490+30860*Tally.work u := by
  have h := Tally.estimates u
  have s := Tally.bounded a u
  unfold left wall Setup.wall origin tick count base Setup.base pad
  omega

theorem date (a : α → Bool) (u : Tally.Program α) :
    2+origin a u=tick (count a u) ∧
    (origin a u:Int)-↑(ray (wall u) (count a u))=site a u := by
  have d := fixed u
  have h := (align a u).2
  unfold origin tick ray site
  have k : 54≤count a u := by unfold count;omega
  omega

theorem rayRoom (a : α → Bool) (u : Tally.Program α) : 2≤ray (wall u) (count a u) := by
  have l := room u
  unfold ray
  omega

theorem arrive (a : α → Bool) (u : Tally.Program α) (p : Plan α) :
    Ready (steps (seed a u p) (2+origin a u)) (ray (wall u) (count a u))
      (state a p (Tally.total a u/27)) (data a u p) (count a u/27) := by
  have h := Waiting.arrive (room u) (raw a u p)
  rw [Nat.zero_add,(align a u).1,leading] at h
  rw [(date a u).1,(align a u).1]
  exact h

end Field.Pair.Prime.SixPulse.Command.Nor.Initial

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
