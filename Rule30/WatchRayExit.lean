import Rule30.WatchRayWall

/-!
A finite motion program can send its whole output to this reader.
A common bound on the time before the stationary return fixes the
same guard for several programs. No controller switch is performed.
-/
namespace Rule30.Watched.Control.Motion.Vault.Ray

open FeedRail Store
open Twelve.Guard (countFor)
open Diagonal.Packets.Ground renaming right → ray

structure Probe where
  depth : Nat
  which : Bool
  maps : List Duet.Map
  ops : List Instruction
  budget : Nat

namespace Probe

def cmd (r : Probe) := unit r.depth r.which r.maps
def elapsed (r : Probe) (a : Program) := time a+r.depth+time r.cmd
def ready (r : Probe) (a : Program) := r.elapsed a+(30*countFor r.budget+30)
def back (r : Probe) := rail r.budget (train r.ops probe)
def patch (r : Probe) (x : Nat) := wire x r.depth (compile r.cmd r.back)
def startAt (r : Probe) := width r.cmd+distance r.budget-r.depth
def origin (r : Probe) (a : Program) := width a+r.startAt
def control (r : Probe) (a : Program) (x : Nat) := compile a (r.patch (result a x))
def initial (r : Probe) (a : Program) (x : Nat) :=
  shift (r.origin a) (build (r.control a x) x)
def initialAt (r : Probe) (x : Nat) := shift r.startAt (build (r.patch x) x)
def length (r : Probe) (a : Program) :=
  width a+186*(time a/2)+(added r.depth+(reach r.cmd+(distance r.budget+spanFor r.budget r.ops)))
def value (r : Probe) (x : Nat) := Duet.compute r.maps (entry r.depth r.which x)
def finalWord (r : Probe) (x : Nat) := result r.cmd (walk x r.depth)

variable {a : Program} {x y : Nat} {r : Probe}

theorem identical (h : ∀ u<r.depth, readout x u=readout y u) : r.patch x=r.patch y :=
  common h _

theorem encoded (rs : Code Probe) (as : Code Program) (xs : Code Nat) (w : List Bool)
    (e : time (as w)%2=0) :
    let n := fun v => (rs v).origin (as v)
    let m := fun v => (rs v).length (as v)
    let p := fun v => (rs v).control (as v) (xs v)
    (FeedRail.encoding n m p xs).row w=(rs w).initial (as w) (xs w) := by
  apply FeedRail.encoded
  apply Motion.fixed _ _ e
  apply left_wall _ _ _ (final_ground _ _)
  unfold distance countFor
  omega

theorem begins (h : legal a x=true) (r : Probe) :
    run (r.initial a x) (time a)=r.initialAt (result a x) := by
  rw [initial,origin,shifts,moved,control,←start,journey h]
  rfl

theorem arrived (fit : r.elapsed a≤r.budget) (h : legal a x=true) :
    run (r.initial a x) (time a+r.depth)=
      shift (distance r.budget) (start r.cmd r.back (walk (result a x) r.depth)) := by
  have e : r.startAt+r.depth=width r.cmd+distance r.budget := by
    unfold startAt distance countFor
    unfold elapsed at fit
    omega
  rw [run_add,begins h,initialAt,moved,start,←shifts,←e,shifts]
  funext i
  have z := congrFun (across (result a x) r.depth (compile r.cmd r.back)) (i-↑r.depth-↑r.startAt)
  rw [ray,show i-↑r.depth-↑r.startAt+↑r.depth=i-↑r.startAt by omega] at z
  exact z

theorem finished (fit : r.elapsed a≤r.budget) (h : legal a x=true) :
    run (r.initial a x) (r.elapsed a)=
      shift (distance r.budget) (build r.back (r.finalWord (result a x))) ∧
    Duet.Holds (r.finalWord (result a x)) (r.value (result a x)) := by
  obtain ⟨f,g⟩ := process r.depth (walk (result a x) r.depth) r.which r.maps
  rw [elapsed,run_add,arrived fit h,moved,cmd,journey f]
  exact ⟨rfl,g⟩

private theorem place (r : Probe) (x : Nat) :
    shift (distance r.budget) (build r.back x)=
    Twelve.start (countFor r.budget) (countFor r.budget) x (train r.ops probe) := by
  apply FeedRail.place _ _ (Twelve.extract _ _)
  intro j hj
  have f (z : Nat) : (Twelve.pack (countFor r.budget) z).testBit j=(1992:Nat).testBit (j%12) := by
    have k : Match (Twelve.pack (countFor r.budget) z >>> (12*(j/12))) 1992 12 :=
      Match.same (Twelve.count _ z (by omega))
    have u := k (j%12) (by omega)
    rw [Nat.testBit_shiftRight,show 12*(j/12)+j%12=j by omega] at u
    exact u
  rw [f,f]

theorem schedule (fit : r.elapsed a≤r.budget) (h : legal a x=true) :
    match verdict r.ops (Duet.first (r.value (result a x))) with
    | none => ¬alarm.eventually (r.initial a x)
    | some i => First (r.initial a x) (r.ready a+(100*i+1)) := by
  obtain ⟨d,e⟩ := finished fit h
  rw [place] at d
  have s := Twelve.Guard.buffered (d:=countFor r.budget) (by unfold countFor;omega) d
  obtain ⟨u,v⟩ := Twelve.transfer e.tag (countFor r.budget) (train r.ops probe)
  rw [Twelve.phase,decide_eq_false (by unfold countFor;omega : ¬countFor r.budget%2=1),
    Bool.xor_false] at u
  have g := s.trans v
  have k := exact_time r.ops u
  cases z : verdict r.ops (Duet.first (r.value (result a x))) <;> rw [z] at k
  · exact mt g.eventual.mp k
  rename_i i
  exact g.completes (n:=100*i+1) k

end Probe
end Rule30.Watched.Control.Motion.Vault.Ray
