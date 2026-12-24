import Rule30.CouplerStripeDockTurns

/-! One fixed six-periodic carrier. The western patch depends
only on the receiver pair and second count, even if the first incoming
command is absent forever. -/
namespace Rule30.WriteChain.Dock
open Duplex (Bits Code Active First origin wire carrier base date signal read Report)
open Halo (Near)
open Splice (pin steps arm pause clock drive writeTime result aligned source span)
open Strip
open Rule30.Coupler
open Coupler.Stripe (offset ray Tail Match)
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

def field (p : Code) (m : Nat) : Row := fun j =>
  if j<source 1 m then Splice.west (p 0) 1 m j
  else Relay.row p 0 (5+(j-source 1 m))

def slot (N q : Nat) := N*q+1

theorem timing (N q : Nat) : turn N q=writeTime (slot N q) := by
  unfold slot turn shift writeTime date
  rw [Nat.mul_assoc]
  omega

theorem west (p : Code) (m : Nat) :
    Near (field p m) (Splice.west (p 0) 1 m) (source 1 m-1) := by
  intro i l
  rw [field,if_pos (by omega)]

theorem aperture (p : Code) (m t : Nat) (j : Int) (b : 0≤j) :
    ray (field p m) t (source 1 m+j)=ray (Relay.row p 0) t (5+j) := by
  let e := 5-source 1 m
  have g : Tail (field p m) (offset (Relay.row p 0) e) (source 1 m) := by
    intro i l
    rw [field,if_neg (by omega),offset]
    congr 1;unfold e;omega
  rw [Stripe.rayTail g t _ (by omega),ray,Stripe.offsetRun,offset,offset,ray,offset]
  congr 1;unfold e;omega

variable {p : Code} {m N q k : Nat}

theorem wait (h : First (Relay.tail p 0) k) :
    Ready (field p m) (p 0) m (writeTime k) := by
  have l := h.positive
  refine ⟨west _ _,by unfold writeTime date;omega,?_⟩
  intro t u
  have b := aperture p m t 0 (by decide)
  rw [Int.add_zero,Int.add_zero] at b
  rw [b,aperture _ _ _ 1 (by decide)]
  exact Splice.history h t u

theorem contact (h : First (Relay.tail p 0) (slot N q)) :
    current (field p m) (shift N q) (pin m)=result (p 0) (p (0+1+slot N q)) := by
  have a := port (field p m) (shift N q) m 0
  rw [Int.add_zero,Int.add_zero] at a
  have c := aperture p m (writeTime (slot N q)) 0 (by decide)
  rw [Int.add_zero,Int.add_zero] at c
  rw [a,show 14+shift N q=writeTime (slot N q) from timing N q,c]
  exact Splice.value h

theorem execute (h : First (Relay.tail p 0) (slot N q)) (a : Period (p 0) m N) :
    Turns (field p m) m N q (p 0) (p (0+1+slot N q)) :=
  turns (by rw [timing];exact wait h) a (contact h)

def flag (x : Row) (m t : Nat) := ray x t (source 1 m+5)

theorem reads (p : Code) (m t : Nat) :
    flag (field p m) m t=signal (Relay.row p 0) t := by
  rw [flag,aperture _ _ _ _ (by decide),show (5:Int)+5=10 by decide,ray,offset,Int.add_comm 10]
  rfl

theorem reports (m : Nat) (h : First (Relay.tail p 0) k) :
    flag (field p m) m (date k)=true ∧ ∀t,6≤t → t<date k → flag (field p m) m t=false := by
  have a := (Relay.reported h).1
  exact ⟨(reads ..).trans a.2.1,fun t l g => (reads ..).trans (a.2.2 t l g)⟩

end Rule30.WriteChain.Dock
