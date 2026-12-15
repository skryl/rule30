import Rule30.ForwardLoomRatio

/-! Every positive trajectory. Halve both arms through the
entire common power of two and once more. The remaining arms
have opposite parity, so the next E is the first mark. -/
namespace Rule30.SparseTag.Ratio
open Depth (group arm line Walk core rounds)
open Rotor.Front.Pair.Compass.Queue.Flare
open Focus.Path (state)

def delay (n : Nat) := 56*(n-core n)+14*rounds n
def half (n : Nat) := core n/2
def payload (n : Nat) :=
  [true,false,false,false]++
    stream (arm ((3*half n+1)/2) false++group ((half n+1)/2))
def index (n : Nat) :=
  size n+delay n+7*(4*(core n+1)+2)+14*(core n+1)+3
def address (n : Nat) := 3*index n

variable (n : Nat)

theorem initial :
    Walk (CTS.initial program (raw n true)) (size n) (stage (3*(n+1)) (n+1)) := by
  have h := Walk.pass (load (line (3*(n+1)) (n+1) false))
  rw [←length n true]
  exact h

theorem descent :
    Walk (stage (3*(n+1)) (n+1)) (delay n) (stage (3*(core n+1)) (core n+1)) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n%2=0
    · rw [delay,show n=2*(n/2) by omega,(Depth.even _).1,(Depth.even _).2,
        Nat.sub_self,Nat.mul_zero,Nat.add_zero]
      exact Walk.refl _
    have a := (Depth.factor (n/2)).1
    have r (m : Nat) (l : core m≤m) :
        delay (2*m+1)=7*(2*(3*(m+1)+(m+1))+2)+delay m := by
      rw [delay,delay,(Depth.odd _).1,(Depth.odd _).2]
      omega
    rw [show n=2*(n/2)+1 by omega,r _ a,(Depth.odd _).1,
      show 3*(2*(n/2)+1+1)=2*(3*(n/2+1)) by omega,
      show 2*(n/2)+1+1=2*(n/2+1) by omega]
    exact (halves _ _).compose (ih _ (by omega))

theorem reduced :
    Walk (stage (3*(core n+1)) (core n+1)) (7*(4*(core n+1)+2))
      (stage (3*half n+1) (half n)) := by
  have a : core n=2*half n := by unfold half;have := (Depth.factor n).2.1;omega
  rw [a,show 3*(2*half n+1)=2*(3*half n+1)+1 by omega,
    show 7*(4*(2*half n+1)+2)=7*(2*(3*half n+1+half n)+4) by omega]
  exact oddHalves ..

theorem terminal :
    Walk (stage (3*half n+1) (half n)) (14*(core n+1)+3) (atPhase 3 (payload n)) := by
  have h := Walk.sweep (mixed (3*half n+1) (half n) (by omega)) (token none)
  rw [lineSize,List.length_append,arm,List.length_append,Depth.count,Depth.count,
    List.length_cons,List.length_nil] at h
  have a : core n=2*half n := by unfold half;have := (Depth.factor n).2.1;omega
  rw [stage,line,show arm (half n) true=group (half n)++[Duel.tag true] from rfl,←List.append_assoc,stream_append,
    show stream [Duel.tag true]=token none from rfl,
    show 14*(core n+1)=7*(3*half n+1+(0+1)+half n) by omega]
  exact h.compose (Strike.third _)

theorem walk : Walk (CTS.initial program (raw n true)) (index n) (atPhase 3 (payload n)) := by
  rw [index,Nat.add_assoc _ _ 3]
  exact (((initial n).compose (descent n)).compose (reduced n)).compose (terminal n)

theorem path : Couple.Path target (raw n true) (index n) :=
  fun j h => ⟨(walk n).live (by simp [atPhase,payload]) j h,(walk n).2 j h⟩

theorem generated : state program (raw n true) (index n)=atPhase 3 (payload n) := (walk n).1

theorem marked : Mark (state program (raw n true) (index n)) := by rw [generated];exact ⟨rfl,rfl⟩

end Rule30.SparseTag.Ratio
