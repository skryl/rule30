import Rule30.TrackSpoolHeraldFixed
import Rule30.LampStopPlate

/-! Interface between a single controller operation and the Plate
packet machine. Selection uses only the original length and one
literal per retained address. All-zero input to the packet machine
means that this controller operation stops. -/
namespace Rule30.TrackSpool.Herald
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin Track LampStop
set_option Elab.async false
set_option maxHeartbeats 2200000

def depth (u : Word) := (Switch.factor u.length).1
def strip (u : Word) := pick (2^(depth u+2)) (2^(depth u+1)) u
def written (P u : Word) := (strip u).flatMap (emit P)

theorem retained (u : Word) (j : Nat) :
    (strip u)[j]?=u[2^(depth u+2)*j+2^(depth u+1)]? :=
  pick_at_of_pos (Nat.two_pow_pos _) _ _ _

theorem allZero {P v : Word} (head : P[0]?=some true)
    (q : ∀ b∈v.flatMap (emit P),b=false) : Plate.clear v := by
  intro b e
  cases b with
  | false => rfl
  | true =>
    have r : true ∈ P := List.mem_of_getElem? head
    exact q _ (List.mem_flatMap.mpr ⟨true,e,r⟩)

variable {α : Type} (a : Alphabet α) (c : Controller α)
  (ne : ∀x b,c.kind x≠.halt → c.output b x≠[])
  {w : List α} {u : Word}

include ne in
theorem launch (g : Ready c w) (f : Frames a c w u) :
    (strip u)[0]?=some (live (entry c w)) ∧
    (Plate.clear (strip u) ↔ kind c w=.halt) ∧
    (kind c w≠.halt → Frames a c (Track.step c w) (written (a.program c) u)) ∧
    u.length%2^(depth u+2)=2^depth u := by
  obtain ⟨h,l,t,q⟩ := command a c ne g f
  have e : depth u=h := Switch.Command.exactDepth l
  have head : (strip u)[0]?=some (live (entry c w)) := by
    rw [retained,Nat.mul_zero,Nat.zero_add,e,t]
  have b : written (a.program c) u=Select (a.program c) u h := by
    rw [written,strip,e];rfl
  refine ⟨head,⟨?_,?_⟩,?_,by rw [e];exact l⟩
  · intro z
    by_cases d : kind c w=.halt
    · exact d
    rw [(entry_live c w).mpr d] at head
    exact False.elim (Bool.false_ne_true (z true (List.mem_of_getElem? head)).symm)
  · intro h
    rw [if_pos h,←b] at q
    obtain ⟨n,r⟩ := q
    apply allZero (starts a c)
    rw [←written,r]
    simp
  intro d
  rw [if_neg d] at q
  rw [b]
  exact q

include ne in
theorem epochs (g : Ready c w) (f : Frames a c w u) :
    let P := a.program c
    let x := cfg P false u
    let i := Switch.Command.index u.length
    Code.epoch x i=Plate.substitution P (strip u) ∧
    Code.epoch x (i+2)=Plate.thinning P (strip u) := by
  have l := (launch a c ne g f).2.2.2
  have first : Code.epoch (cfg (a.program c) false u) (Switch.Command.index u.length)=
      Plate.substitution (a.program c) (strip u) := by
    change Code.epoch (Weave.start (Track.machine (a.program c)).compile (false,u))
      (2*(depth u+2))=_
    rw [Weave.at_round,Weave.Machine.simulated,selected _ _ _ l];rfl
  exact ⟨first,by rw [Plate.follows _ _ (Switch.Command.lengthParity a c),←first];rfl⟩

end Rule30.TrackSpool.Herald
