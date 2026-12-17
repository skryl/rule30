import Rule30.TrackPairReadNineReplay

/-! Start the reader in its initial state at an arbitrary tick.
Every observed report is real. A complete opening and closing pair
survives whenever the observer arrives before the opening. -/
namespace Rule30.TrackPairRead.Nine
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Single (mark span finish Begins tape ray)
open TrackFlag.Walk (date plan valid wins)
set_option Elab.async false
set_option maxHeartbeats 2100000

def listenFrom (f : Nat → Bool) (c t : Nat) := f (c+t)

variable {p : CTS.Program} {w : Word} {e c t u v : Nat} {f : Nat → Bool}

theorem lateMark : mark (listenFrom f c) u ↔ 2≤u ∧ mark f (c+u) := by
  unfold mark listenFrom
  by_cases b : 2≤u
  · rw [show c+u-2=c+(u-2) by omega,show c+u-1=c+(u-1) by omega,
      Nat.add_assoc c u 1,Nat.add_assoc c u 2]
    simp only [b, show 2≤c+u by omega, true_and]
  simp [b]

theorem lateReport (a : report (listenFrom f c) v) : report f (c+v) := by
  obtain ⟨h,u,g,d,q⟩ := a
  refine ⟨(lateMark.mp h).2,c+u,(lateMark.mp g).2,by omega,?_⟩
  intro x l r
  have k := q (x-c) (by omega) (by omega)
  rwa [listenFrom,show c+(x-c)=x by omega] at k

theorem lateSound (a : Shift.hit table (listenFrom f c) t=true) : Shift.hit table f (c+t)=true := by
  rw [same,Reader.atTick] at a ⊢
  obtain ⟨b,g⟩ := a
  exact ⟨by omega,by rw [show c+t-2=c+(t-2) by omega];exact lateReport g⟩

theorem latePair (h : mark f v) (g : mark f u) (d : u+4≤v)
    (q : ∀s,u<s → s<v → f s=false) (r : c+2≤u) :
    Shift.hit table (listenFrom f c) (v+2-c)=true := by
  rw [same,Reader.atTick,alarm,show v+2-c-2=v-c by omega]
  refine ⟨by omega,lateMark.mpr ⟨by omega,by rwa [show c+(v-c)=v by omega]⟩,
    u-c,lateMark.mpr ⟨by omega,by rwa [show c+(u-c)=u by omega]⟩,by omega,?_⟩
  intro x l k
  exact q (c+x) (by omega) (by omega)

theorem lateAccepts (a : Begins p) (g : valid p e) (h : wins p w e)
    (v : tape p w e (ray p e)=true) (l : c+4≤date p e) :
    Shift.hit table (listenFrom (sample p ((Queue.code p).row w)) c) (finish p e+1-c)=true := by
  have b : date p e+6≤finish p e := by unfold finish span;omega
  have u := openMark a g h v
  rw [observed,show finish p e+1=finish p e-1+2 by omega]
  refine latePair (closeMark a g h) u (by omega) ?_ (by omega)
  intro x y z
  by_cases n : date p e≤x
  · exact quiet g h n (by omega)
  rw [show x=date p e-2+1 by omega]
  exact u.2.2.2.2.1

end Rule30.TrackPairRead.Nine
