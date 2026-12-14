import Rule30.TransitRelayClock

/-!
The same high storage rays read out the unbounded register for
every gate, every input and every time within a round. Reading
a prefix of m such rays suffices for precision m. At a launch the
gate and the three operands themselves select the decoding table.
-/
namespace Rule30.Transit.Relay
open Ruler (frame)
open Arithmetic (Tape Agree)
open Ruler.Tapped.Flow (Digital)

def ray (i : Nat) := clock.ray (i+3)
def raw (x : Row) : Tape := fun i => x (ray i)
def bank (g : Gate) (d : Bits) (t : Nat) : Ruler.Tapped.Flow.Bits :=
  fun k => raw (frame ((State.mk d k).encode g) t)

def read (x : Row) (m : Nat) := Post.decode (bank (tag x) (inputs x) 0) (raw x) m

theorem ray.low (i : Nat) : ray i<0 := by
  have h : clock.ray (i+3)<clock.ray 2 := rays.earlier (by omega)
  rw [sites.2.2] at h
  exact h

theorem bank.digital (g : Gate) (d : Bits) (t : Nat) : Digital (bank g d t) := by
  intro i k
  have a : (State.mk d (k+2^i)).start g=(State.mk d k).start g+256*2^(i+3) := by
    simp only [State.start,State.rank,State.out,Nat.pow_add]
    omega
  have p : Rightmost ((State.mk d (k+2^i)).encode g)
      ((State.mk d k).encode g) (ray i) := by
    rw [State.encode,State.encode,a]
    exact rays.shift (i+3) _
  exact (show ∀ b c : Bool, b≠c → b= !c by decide) _ _ (Ruler.front p t).1

theorem bank.full (g : Gate) (d : Bits) (t m : Nat) (w : Tape) :
    ∃ k<2^m, ∀ r, Agree m (bank g d t (k+2^m*r)) w := Lag.assign (bank.digital g d t) m w

namespace State
variable (s : State) (g : Gate)

theorem recover (m t : Nat) :
    Post.decode (bank g s.bits t) (raw (frame (s.encode g) t)) m=s.high%2^m :=
  Post.decode.current (bank.digital g s.bits t) m s.high

theorem read (m : Nat) : Relay.read (s.encode g) m=s.high%2^m := by
  have h := s.recover g m 0
  rw [Ruler.origin] at h
  rw [Relay.read,(s.ready g).tag,(s.ready g).read]
  exact h

theorem current (k m : Nat) :
    Relay.read (frame (s.encode g) (256*k)) m=(s.iter g k).high%2^m := by
  rw [s.forever,read]

theorem unique (y : State) (f : Gate) (eq : s.encode g=y.encode f) :
    g=f ∧ s=y := by
  have a := s.ready g
  have b := y.ready f
  have d : s.bits=y.bits := by rw [← a.read,eq,b.read]
  let m := s.high+y.high
  have h : s.high=y.high := by
    have l : m<2^m := Nat.lt_two_pow_self
    have u := s.read g m
    rw [eq,y.read,Nat.mod_eq_of_lt (show y.high<2^m by unfold m at *;omega),
      Nat.mod_eq_of_lt (show s.high<2^m by unfold m at *;omega)] at u
    exact u.symm
  exact ⟨by rw [← a.tag,eq,b.tag],(show s=⟨s.bits,s.high⟩ from rfl).trans (by rw [d,h])⟩

end State
end Rule30.Transit.Relay
