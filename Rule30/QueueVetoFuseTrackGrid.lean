import Rule30.QueueVetoFuseTrackCode

/-! Keep every 2^m-th input symbol. Non-grid data are unrestricted.
The descending sequence of even-length passes has a common cost
on all such inputs. -/
namespace Rule30.QueueVeto.FuseTrack
open Rotor.Front.Pair.Compass hiding after bit
open Queue.Flare (Base same inspect interior)
open Queue.Flare.Mill (slide slideRun)
open Queue.Fast (Clock)
open Queue.Binary (age body)
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Ruler (frame)
open TrackSignal
open Quick.Seven.Library.Steer.Back (repair restore)
set_option maxRecDepth 8192
set_option Elab.async false
namespace Grid
open Track (machine thin)
open Track.Timing (ten sticky)
open Queue.Flare.Focus.Path (live)

def block (b : Bool) : Word := [false,false,b,false,false]
def P := block true
def Good (m : Nat) (b : Bool) (w : Word) :=
  w.length=2^m*5 ∧ ∀ i : Fin 5,w[2^m*i.val]?=(block b)[i.val]?

def rank (w : Word) := 40*w.length-10
def base (w : Word) := 40*w.length-200

variable {w : Word} {m : Nat} {b : Bool}

theorem length (g : Good m b w) : 5≤w.length := by
  have := Nat.two_pow_pos m
  rw [g.1];omega

theorem limit (g : Good m b w) : 8*w.length+20≤rank w := by
  have := length g
  unfold rank;omega

theorem same (g : Good 0 b w) : w=block b := by
  apply List.ext_getElem?
  intro i
  by_cases e : i<5
  · simpa using g.2 ⟨i,e⟩
  rw [List.getElem?_eq_none (by have l := g.1;change w.length=5 at l;omega),
    List.getElem?_eq_none (by change 5≤_;omega)]

theorem half (g : Good (m+1) b w) : Good m b (thin w) := by
  constructor
  · rw [Track.thin_length,g.1,Nat.pow_succ];omega
  intro i
  rw [Track.thin_at,←Nat.mul_assoc,←Nat.pow_succ',g.2]

theorem lower (g : Good m b w) (t : Nat) :
    atRank P w (base w+t)=atRank P (block b) t := by
  induction m generalizing w with
  | zero =>
    rw [same g,show base (block b)=0 from rfl,Nat.zero_add]
  | succ m ih =>
    have z := g.1
    rw [Nat.pow_succ] at z
    have v := Nat.two_pow_pos m
    have c : Weave.cost (machine P).compile (false,w)=20*w.length := by
      rw [Track.Timing.sweep_cost _ _ _ (by decide),if_neg (by decide),Nat.add_zero]
    have d : base w=Weave.cost (machine P).compile (false,w)+base (thin w) := by
      rw [c,base,base,Track.thin_length];omega
    change iterateSource CTS.next (Weave.start (machine P).compile (false,w)) (base w+t)=_
    rw [d,Nat.add_assoc,Code.plus,Weave.step,Weave.Machine.exactly,
      Track.halve,decide_eq_false (by omega : w.length%2≠1)]
    exact ih (half g)

theorem below (g : Good m b w) : base w+190=rank w := by
  have := length g;unfold base rank;omega

theorem selected (g : Good m b w) :
    Weave.Stops (machine P).compile (false,w) ↔ b=false := by
  exact TrackSignal.selected (P:=P) (s:=0) (by constructor <;> rfl)
    w m b g.1 (g.2 ⟨2,by decide⟩)

end Grid
end Rule30.QueueVeto.FuseTrack
