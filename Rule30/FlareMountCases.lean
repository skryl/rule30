import Rule30.FlareMountRobust

namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Forest.Mount
open CTS (Program Config next halted initial)
set_option Elab.async false
open Fast (Clock raw shape)
open Focus.Path (live state)
open Ruler (frame)

open Prefix (alarm)

def three : Program where
  size := 3
  positive := by decide
  rules i := if i.val=0 then [true,true,true,true]
    else if i.val=1 then [true,false,false] else []

def strong : Mask three := fun i => i.val==0

theorem unaligned : ¬Aligned three := fun h => (by decide :
    (three.rules ⟨0,by decide⟩).length%three.size≠0) (h _)

theorem robustThree : Robust three strong := by
  unfold Robust
  decide +kernel

theorem coversThree : Covers three strong := by
  unfold Covers
  decide +kernel

theorem completeThree : Traps three := capture robustThree coversThree
def threeCertificate : CTS.Certificate three := full completeThree

theorem delayed :
    (tapeAt three [false,true,false] 3).tape=[true,false,false] ∧
    (tapeAt three [false,true,false] 4).tape=[false,false,true,true,true,true] ∧
    ¬alarm.eventually ((patched three).row [false,true,false]) := by
  refine ⟨rfl,rfl,(bypass (j:=3) ?_).2⟩
  intro u
  exact (by decide : (4:Nat)%3≠0) (u [false,false] rfl)

theorem stopped :
    (tapeAt three [false,true] 2).tape=[true,false,false] ∧
    halted (tapeAt three [false,true] 5) ∧
    alarm.eventually ((patched three).row [false,true]) :=
  ⟨rfl,rfl,(fullCorrect completeThree _).mp ⟨5,rfl⟩⟩

def short : Program where
  size := 2
  positive := by decide
  rules i := if i.val=0 then [false] else []

def missed (n : Nat) := List.replicate (2*n) false++[true]

theorem late (n : Nat) :
    tapeAt short (missed n) (2*n)=initial short [true] := by
  rw [tapeAt,Focus.Path.state,missed,←zero,prefixZeros,Nat.zero_add,start]
  have g : phase short (2*n)=(initial short [true]).phase := by
    apply Fin.ext
    change 2*n%2=0
    omega
  rw [g];rfl

theorem misses (n : Nat) :
    (tapeAt short (missed n) (2*n+1)).tape=[false] ∧
    halted (tapeAt short (missed n) (2*n+2)) ∧
    Mill.Socket.Quiet (Mill.trace ((patched short).row (missed n)) 2) ∧
      ¬alarm.eventually ((patched short).row (missed n)) := by
  have l := late n
  unfold tapeAt at l
  refine ⟨?_,?_,bypass (j:=2*n) ?_⟩
  · rw [tapeAt,Focus.Path.successor,l];rfl
  · rw [tapeAt,Focus.Path.successor,Focus.Path.successor,l];rfl
  rw [late]
  intro u
  exact (by decide : (1:Nat)%2≠0) (u [] rfl)

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Forest.Mount
