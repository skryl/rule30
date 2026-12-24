import Rule30.CouplerStripeRelayEntry

/-! The incoming bit is the actual output cell of the
preceding station on this orbit. On each lane the input is six
sites east, six ticks before the destination write. -/
namespace Rule30.WriteChain.Relay
open Duplex (Bits Code Active First origin wire carrier base date signal read Report)
open Halo (Near Mark)
open Rule30.Coupler
open Coupler.Stripe (offset ray Tail Match)
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

def resultA (p : Code) (i k : Nat) := ray (row p i) (date k+2) 5
def resultB (p : Code) (i k : Nat) := ray (row p i) (date k+3) 6

theorem positions (p : Code) (i k : Nat) :
    let t := date k
    resultA p i k=run (wire p) (t+2) (site i+↑t+2) ∧
    resultB p i k=run (wire p) (t+3) (site i+↑t+4) := by
  dsimp only
  rw [resultA,resultB,cell,cell]
  constructor <;> congr 1 <;> unfold site start <;> omega

theorem preceding (p : Code) (i t : Nat) (j : Int) :
    ray (row p (i+1)) t j=ray (row p i) t (j+12) := by
  rw [cell,cell]
  congr 1
  unfold start
  omega

variable {p : Code} {i k : Nat}

theorem next (h : First (tail p i) (k+1)) (l : 0<k) : First (tail p (i+1)) k := by
  refine ⟨l,?_,?_⟩
  · intro j r
    exact (show tail p (i+1) j=tail p i (j+1) by
      unfold tail;rw [show i+1+1+j=i+1+(j+1) by omega]).trans (h.before _ (by omega))
  rw [show tail p (i+1) k=tail p i (k+1) by
    unfold tail;rw [show i+1+1+k=i+1+(k+1) by omega]]
  exact h.live

theorem incoming (h : First (tail p i) (k+1)) :
    let s := p (i+1+(k+1))
    resultA p (i+1) k=s.1 ∧ resultB p (i+1) k=(s.1 && !s.2) := by
  have z := enters h
  rw [show date (k+1)-4=date k+2 by unfold date;omega] at z
  have u := z.second 18 (by decide) (by decide)
  dsimp only
  rw [resultA,resultB,preceding,preceding,show (5:Int)+12=17 by decide,
    show (6:Int)+12=18 by decide]
  exact ⟨z.c,u⟩

structure Link (p : Code) (i k : Nat) : Prop where
  first : Match (ray (row p i) (date k+2))
    (blockA ((p i).1 ^^ (p i).2) (p i).2 (resultA p (i+1) k)) 5 13
  second : Match (ray (row p i) (date k+3))
    (blockB (p i).2 (resultA p (i+1) k) (resultB p (i+1) k)) 6 13
  outA : resultA p i (k+1)=
    (((p i).1 ^^ (p i).2) ^^ ((!(p i).2) && resultA p (i+1) k))
  outB : resultB p i (k+1)=
    ((p i).2 ^^ (resultA p (i+1) k && resultB p (i+1) k))

theorem link (h : First (tail p i) (k+1)) : Link p i k := by
  have z := enters h
  rw [show date (k+1)-4=date k+2 by unfold date;omega] at z
  have a := z.first
  have b := z.second
  have u := incoming h
  dsimp only at u
  rw [←u.1] at a
  rw [←u.2,←u.1] at b
  refine ⟨a,b,?_,?_⟩
  · rw [resultA,show date (k+1)+2=date k+2+6 by unfold date;omega]
    exact transferA a
  rw [resultB,show date (k+1)+3=date k+2+1+6 by unfold date;omega]
  exact transferB b

theorem copy (h : First (tail p i) (k+1)) (e : p i=(false,false)) :
    resultA p i (k+1)=resultA p (i+1) k ∧ resultB p i (k+1)=resultB p (i+1) k := by
  have g := link h
  rw [g.outA,g.outB,e,(incoming h).1,(incoming h).2]
  simp

end Rule30.WriteChain.Relay
