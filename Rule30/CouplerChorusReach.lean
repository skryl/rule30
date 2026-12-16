import Rule30.CouplerChorus

/-! A later departure from thirteen times the delay farther east
is exactly that many links farther from the same receiver. It
suffices to restore thirty-nine sites per extra link. -/
namespace Rule30.Coupler.Chorus
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass hiding bit
open Queue (launch)
open Queue.Fast (Clock raw)
open Queue.Flare (Base bit)
open QueueVeto.FuseLine (live pulse First)
open Return (prog)
open Beacon (Fires)
open Surge (mark scale rank)
open Current (clock line pin time stamp span epoch station hops Hear Report range)
open QueueVeto.FuseLine (relay)
set_option maxHeartbeats 410000
set_option maxRecDepth 6200
set_option Elab.async false

variable {x y : Row} {s : Int} {d m : Nat}

theorem fromRange (h : live y s) (g : Current.Range x y s d) (r : 39*m≤d)
    (e : 0<m) :
    First x (s-13*↑m) (26*m) ∧
    ∀a,a+13≤26*m → Hear (run x a) (s-13*↑m) := by
  let k := s-13*↑m
  have z (t : Nat) (p : t≤26*m) : run x t k=run y t k :=
    light_cone (fun i q _ => g i (by unfold k at q;omega))
  have u (t : Nat) (p : t≤26*m) : pulse x k t ↔ pulse y k t := by
    rw [pulse,pulse,z _ (by omega),z _ (by omega),z _ p]
  have q := relay h e
  have v := (u _ (Nat.le_refl _)).mpr q.1
  refine ⟨⟨v,fun t p w => q.2 _ p ((u _ (by omega)).mp w)⟩,?_⟩
  intro a l
  apply Current.matchEar (m:=m) (t:=26*m-2) (by omega) _ _ (by omega)
  · rw [Nat.sub_add_cancel (by omega)]
    exact v
  intro t p
  exact (z _ (by omega)).trans (Current.clear h (by omega))

variable (P u : Word) (j n i : Nat)

def stride := (clock P).P*scale j
def shift := delay (stride P j) i
def pick := trial (stride P j) n i
def start := time P u j (pick P j n i)
def target := hops (span P j)+shift P j i
def raw := line P u j (pick P j n i)
def arrive := start P u j n i+26*target P j i

theorem positive : 0<stride P j := Nat.mul_pos (clock P).positive (Nat.two_pow_pos _)

theorem begins :
    start P u j n i=time P u j n+13*shift P j i := by
  rw [start,time,time,stamp,stamp,pick,trial,Nat.mul_add (scale j),←Nat.add_assoc,
    Nat.mul_add,shift,delay,stride,Nat.mul_assoc (clock P).P,
    Nat.mul_left_comm (scale j) 13,Nat.mul_left_comm (clock P).P 13]

theorem stationary :
    station P u j n=pin P u j (pick P j n i)-13*↑(target P j i) := by
  have l := begins P u j n i
  unfold start at l
  unfold station pin target
  rw [l]
  omega

theorem receipt :
    arrive P u j n i=time P u j n+26*hops (span P j)+39*shift P j i := by
  rw [arrive,begins,target]
  omega

theorem increasing :
    arrive P u j n i<arrive P u j n (i+1) := by
  have g : shift P j i<shift P j (i+1) :=
    Nat.mul_lt_mul_of_pos_left (grows _ _) (positive P j)
  rw [receipt,receipt]
  omega

end Rule30.Coupler.Chorus
