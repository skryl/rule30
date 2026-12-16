import Rule30.TrackFlagWalkKey

/-! The only long-term state is an armed bit. The first nonblank
pair after a key disarms the reader. A report also requires proof
from the current and previous views that the reader just stood still. -/
namespace Rule30.TrackFlag.Walk
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Ruler (frame)
set_option Elab.async false
set_option maxHeartbeats 2300000

def high (p : CTS.Program) (x : Row) (t : Nat) := view p x t 0 || view p x t 1

def armed (k h : Nat → Bool) : Nat → Bool
  | 0 => false
  | t+1 => (k t || armed k h t) && !h t

def alarm (p : CTS.Program) (x : Row) (t : Nat) :=
  armed (key p x) (high p x) t && high p x t && seen p x t

theorem interval (k h : Nat → Bool) (t : Nat) :
    armed k h t=true ↔ ∃s,s<t ∧ k s=true ∧ ∀u,s≤u → u<t → h u=false := by
  induction t with
  | zero => simp [armed]
  | succ t ih =>
    rw [armed,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',ih]
    constructor
    · rintro ⟨v|⟨s,l,q,z⟩,f⟩
      · exact ⟨t,by omega,v,fun u a b => by rwa [show u=t by omega]⟩
      refine ⟨s,by omega,q,?_⟩
      intro u a b
      by_cases g : u=t
      · rwa [g]
      exact z _ a (by omega)
    rintro ⟨s,l,q,z⟩
    refine ⟨?_,z t (by omega) (by omega)⟩
    by_cases g : s=t
    · left;rwa [←g]
    exact .inr ⟨s,by omega,q,fun u a b => z _ a (by omega)⟩

variable {p : CTS.Program} {t e : Nat} {x : Row} {w : Word}

theorem quietAt (l : date p e≤t) (u : t<finish p e) :
    high p x t=false ↔ quiet x t (ray e) := by
  simp only [high,Bool.or_eq_false_iff,cell (t:=t) (e:=e) (by omega) u,Int.add_zero,quiet]

theorem blankInterval :
    (∀t,date p e≤t → t<finish p e → high p x t=false) ↔
      clear x (date p e) (ray e) (duration e) := by
  rw [←triangle]
  constructor
  · intro h j l
    have u : date p e+j<finish p e := by unfold finish;omega
    exact (quietAt (by omega) u).mp (h _ (by omega) u)
  intro h t l u
  apply (quietAt l u).mpr
  unfold finish at u
  simpa only [Nat.add_sub_of_le l] using h (t-date p e) (by omega)

theorem finalView (p : CTS.Program) (e : Nat) (x : Row) :
    view p x (finish p e) 0=frame x (date p e+duration e) (ray e-1) ∧
    view p x (finish p e) 1=frame x (date p e+duration e) (ray e) := by
  rw [view,view,(endAt p e).1,Int.add_zero,
    show ray e-1+↑(finish p e)+1=ray e+↑(finish p e) by omega]
  exact ⟨rfl,rfl⟩

theorem reached (g : clear ((Queue.code p).row w) (date p e) (ray e) (duration e)) :
    high p ((Queue.code p).row w) (finish p e)=true := by
  rw [high,(finalView p e _).2,crest g (marker p w e),Bool.or_true]

theorem endSeen (g : valid p e) (h : wins p w e) :
    seen p ((Queue.code p).row w) (finish p e)=true := by
  have y := empty g h
  have f : clear ((Queue.code p).row w) (date p e) (ray e) (duration e) := by
    intro i l u
    apply y i (by omega)
    unfold ray depth at u
    omega
  apply identifies (by unfold finish duration;omega) (endAt p e).2
  rw [(finalView p e _).1,(finalView p e _).2,crest f (marker p w e),
    before (fun i l u => y i l (by unfold ray depth at u;omega))]
  decide

end Rule30.TrackFlag.Walk
