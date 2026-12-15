import Rule30.WatchHeadShadowAction

/-! After the incoming pulse arrives, the top rays can interfere
with a growing number of cells. If the low residue is fixed by an
address convention, all higher digits remain recoverable at every
delay for which those taps still lie outside its cone. -/
namespace Rule30.HeadShadow
open Packet Plan.Packed Ruler HeadChip HeadFork
open HeadLift (beat drive belt Rail Quiet)
open Quad.Glider.Courier (Below paste)

open Arithmetic (Transform Unitriangular)

variable {x y : Row} {j : Int}

theorem protectedBelow (h : Below x y j) (t : Nat) :
    Below (frame x t) (frame y t) (j-2*↑t) := by
  intro k l
  apply light_cone
  exact fun i _ b => h i (by omega)

namespace Receiver

variable (e : Receiver)

def delay (t : Nat) : Transform := fun v => e.register (frame (e.attach v) t)

theorem lawfulDelay (t : Nat) : Unitriangular (e.delay t) := by
  intro u v i h
  have r : ∀ k>e.j-1-↑i,e.attach u k=e.attach v k := by
    intro k l
    rw [attach,attach]
    split
    · rw [h _ (by omega)]
    rfl
  simp only [delay,register]
  have f : ∀ a b c : Bool,((a ^^ c) ^^ (b ^^ c))=(a ^^ b) := by decide
  rw [f,xorFrame r,e.attached,e.attached,f]

def delayed (t i s : Nat) (y : Row) : Arithmetic.Tape :=
  fun r => if r<e.clock.tap i then e.delay t (e.clock.state s) r else e.register y r

def decodeAt (t i s : Nat) (y : Row) (w : Nat) :=
  e.clock.decode (e.delay t) (e.delayed t i s y) w

theorem through (v t : Nat) :
    e.delay t (e.clock.state v)=e.register (frame (e.phase v) t) := by
  rw [delay,e.state,e.restore]

theorem kept (i s t m w : Nat) (x : Row) (h : Below x (e.phase (2^i*m+s)) e.j)
    (bound : e.ray i+2*↑t<e.j) :
    e.decodeAt t i s (frame x t) w=(2^i*m+s)%2^w := by
  apply e.clock.read (e.lawfulDelay t)
  intro v _
  rw [delayed]
  split
  · rename_i c
    have k : v<i := by
      apply Nat.lt_of_not_ge
      intro d
      rcases Nat.eq_or_lt_of_le d with a|a
      · rw [a] at c;omega
      have := e.clock.increasing a
      omega
    rw [Nat.add_comm (2^i*m)]
    exact (e.clock.periodic (e.lawfulDelay t) s i m k).symm
  rename_i c
  rw [Odometer.Clock.sample,e.through,register,register,
    protectedBelow h t _ (by unfold ray at bound;omega)]

end Receiver

namespace Spot

variable {e : Receiver} {i : Nat} (s : Spot e i)

def Safe := e.ray i+2*↑(s.phase+3:Nat)<e.j

theorem safe (l : 34≤i) : s.Safe := by
  have g := (e.bounded i).2
  unfold Safe phase
  omega

theorem operate {m : Nat} (a : s.Safe) (h : Below x (e.phase (s.level m)) e.j) :
    Uses (frame x s.phase) (e.ray i) (s.bit m) s.kind := by
  apply s.receive
  intro k _ l
  rw [←s.clock,add]
  exact protectedBelow h _ _ (by unfold Safe at a;omega)

theorem keep {m : Nat} (a : s.Safe) (h : Below x (e.phase (s.level m)) e.j)
    (t w : Nat) (l : t≤s.phase+3) :
    e.decodeAt t i (s.u/15) (frame x t) w=s.level m%2^w :=
  e.kept i _ _ m _ x h (by unfold Safe at a;omega)

end Spot

end Rule30.HeadShadow
