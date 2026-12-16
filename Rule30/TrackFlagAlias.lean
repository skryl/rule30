import Rule30.TrackFlagBoot
import Rule30.TrackBeaconExtent

/-! Every receiver also carries arbitrarily late full halting histories
for other CM2 inputs. These are canonical, aligned starts on the very
same row. Both proposed flags veto them on a looping installation. -/
namespace Rule30.TrackFlag.Boot
open TrackBeacon (Word code age Train)
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track.Twin.Fixed (P)
open Fixed (packed serial)
open Ruler (frame)
set_option Elab.async false
set_option maxHeartbeats 2100000
set_option maxRecDepth 4000

theorem prepared (a : Mount) (p : Two.CM.Table) (s : Two.CM.State) :
    (∃t,a.Stop P (packed p s) t) ↔ Two.CM.Terminates p s := by
  rw [Mount.source]
  exact (Track.Twin.Fixed.correct (Two.CM.program p) (Two.CM.start p s)).trans
    ((Two.CM.correct p s).trans (Two.CM.partialRun p s))

theorem timed (a : Mount) (v : Word) :
    (Weave.input v).length≤a.start P v := by
  have h (u : Word) : u.length≤code P u := by
    induction u with
    | nil => exact Nat.zero_le _
    | cons b u ih => rw [code,List.length_cons];omega
  rw [Mount.start,age,Nat.mul_zero,Nat.pow_zero,Nat.one_mul]
  exact Nat.le_trans (Nat.le_trans (h _) (Nat.le_add_left _ _))
    (Nat.le_mul_of_pos_left _ (by have := a.width;omega))

def authentic (a : Mount) (v : Word) (l t : Nat) :=
  check a v l ∧ l≤t ∧ a.Stop P v t ∧ ∃K,Train a.device (frame a.x l) K

theorem runFor (a : Mount) (p : Two.CM.Table) (s : Two.CM.State)
    (ok : Two.CM.Terminates p s) :
    ∃l t,s.x≤l ∧ authentic a (packed p s) l t := by
  have len : s.x≤(Weave.input (packed p s)).length :=
    TrackBeacon.Extent.small (Two.CM.program p) (Two.CM.start p s)
  obtain ⟨t,k,g,h⟩ := (prepared a p s).mpr ok
  have launch : a.start P (packed p s)≤t := by
    obtain ⟨r,_,_,_,e⟩ := g
    exact Nat.le.intro e.symm
  have nonempty : packed p s≠[] := TrackBeacon.twinWord Universal.program
    (Universal.initial (Two.CM.program p) (Two.CM.start p s))
  refine ⟨_,t,Nat.le_trans len (timed a _),(inspect a _ _).mpr rfl,launch,⟨k,g,h⟩,k,?_⟩
  rw [Mount.startup]
  exact TrackBeacon.train _ nonempty ((Mount.low g).mp h)

theorem available (a : Mount) (D z : Nat) :
    ∃l t,D<l ∧ authentic a (packed Two.CM.example3 ⟨0,D+1,z⟩) l t :=
  runFor a Two.CM.example3 ⟨0,D+1,z⟩ ((Two.CM.example3_result _ _).mpr (Nat.succ_pos _))

theorem forbidden {m : Mode} {q : Nat} (g : Fits m q) (b : Bool)
    (p : Two.CM.Table) (s : Two.CM.State) (f : ¬Two.CM.Terminates p s)
    (p' : Two.CM.Table) (s' : Two.CM.State) (l t : Nat) :
    let a := setup m q b (packed p s)
    authentic a (packed p' s') l t → gate m a.q a.x l=false := by
  intro a w
  apply Bool.eq_false_iff.mpr
  intro r
  have i : enter m a (serial p' s') l := ⟨w.1,r⟩
  have e := ((admission g b (serial p s) (serial p' s') l).mp i).1
  have eq : packed p' s'=packed p s := congrArg Fixed.counted e
  have t' : a.Stop P (packed p' s') t := w.2.2.1
  rw [eq] at t'
  exact f ((prepared a p s).mp ⟨t,t'⟩)

theorem veto {m : Mode} {q : Nat} (g : Fits m q) (b : Bool) (D z : Nat) :
    let a := setup m q b (packed Two.CM.example3 ⟨0,0,z⟩)
    (¬∃t,heard m a t) ∧
    ∃l t,D<l ∧ authentic a (packed Two.CM.example3 ⟨0,D+1,z⟩) l t ∧
      gate m a.q a.x l=false := by
  intro a
  have no : ¬Two.CM.Terminates Two.CM.example3 ⟨0,0,z⟩ :=
    fun h => Nat.lt_irrefl 0 ((Two.CM.example3_result 0 z).mp h)
  obtain ⟨l,t,d,w⟩ := available a D z
  exact ⟨fun r => no ((cm g b _ _).mp r),l,t,d,w,
    forbidden g b _ _ no Two.CM.example3 ⟨0,D+1,z⟩ l t w⟩

end Rule30.TrackFlag.Boot
