import Rule30.CopperGuardAtlasInput

/-!
A finite truth-table evaluation by the unmodified eight-rule
program. The lookup value controls a true halt versus an
infinite recurrence. The index of its generated read is a
function of the arity alone.
-/
namespace Rule30.Copper.GuardAtlas
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Weave (Machine start input letter cost stream middle slot)
open Track (machine)
open Queue.Flare.Focus.Path (live)
open GuardTrack (table source atCommand size chosen)
set_option maxRecDepth 8192

def revival (f : Word → Bool) (x : Word) :=
  shift x+GuardTrack.revival P (expanded f x) (height x.length)
def actual (f : Word → Bool) (x : Word) := atCommand P (raw f x)

variable (f : Word → Bool) (x : Word)

theorem accepts :
    Halts CTS.next CTS.halted (CTS.initial (source P) (input (raw f x))) ↔ f x=true := by
  have e := GuardTrack.exactStop P (expanded f x) fixed (volume f x)
  rw [GuardTrack.initial,selected] at e
  rw [GuardTrack.initial]
  change Weave.Stops (machine P).compile (false,raw f x) ↔ _
  rw [Track.shifted _ _ 2,raw,tape,produced]
  exact e.trans (by cases f x <;> decide)

theorem head :
    ∃ z, (actual f x (index x)).tape=f x::z := by
  have g := GuardTrack.command P (expanded f x) (volume f x)
    (height x.length+1) (Nat.le_refl _)
  change ∃ z, (atCommand P _ (GuardTrack.last _)).tape=(!chosen _ _)::z at g
  rw [selected,Bool.not_not] at g
  rw [actual,index,shifted]
  exact g

theorem width : (actual f x (index x)).tape.length≤GuardTrack.capacity P := by
  rw [actual,index,shifted]
  exact GuardTrack.width _ _ (volume f x)

theorem chose :
    (actual f x (revival f x)).tape=input (if f x then [false] else P) := by
  rw [actual,revival,shifted,GuardTrack.returns _ _ (volume f x),selected]
  cases f x <;> rfl

theorem ongoing : live (source P) (input (raw f x)) (revival f x+1) := by
  apply GuardTrack.alive
  change (actual f x (revival f x)).tape≠[]
  rw [chose,Ne,Weave.empty]
  cases f x <;> decide

theorem limits :
    index x+8<revival f x ∧ endAt f x+3≤index x+GuardTrack.capacity P := by
  have := GuardTrack.small P (expanded f x) (volume f x)
  unfold index endAt revival;omega

theorem empty (q : f x=true) :
    live (source P) (input (raw f x)) (endAt f x) ∧
    (actual f x (endAt f x)).tape=[] := by
  obtain ⟨a,b⟩ := GuardTrack.forty P (expanded f x) (volume f x)
    (by rw [selected,q];rfl)
  refine ⟨?_,by rw [actual,endAt,shifted];exact b⟩
  intro j r
  by_cases p : j<shift x
  · exact ongoing f x j (by unfold revival;omega)
  have e : j=shift x+(j-shift x) := by omega
  change ¬CTS.halted (atCommand P (raw f x) j)
  rw [e,shifted]
  exact a _ (by unfold endAt at r;omega)

end Rule30.Copper.GuardAtlas
