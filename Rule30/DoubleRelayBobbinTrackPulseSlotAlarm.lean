import Rule30.DoubleRelayBobbinTrackPulseSlotRead
import Rule30.Simulation

/-! A simultaneous three-site alarm. A primary always has site 2 high.
At a retry site 1 is low, and site 2 distinguishes the two decisions. -/
namespace Rule30.DoubleRelay.Bobbin.Track.PulseGap.Slot
set_option Elab.async false

def detector : Detector := ⟨0,[false,false,false],by decide⟩

theorem cells (x : Row) : detector.fires x ↔ x 0=false ∧ x 1=false ∧ x 2=false := by
  constructor
  · intro h
    exact ⟨h ⟨0,by decide⟩,h ⟨1,by decide⟩,h ⟨2,by decide⟩⟩
  rintro ⟨a,b,c⟩ ⟨_|_|_|i,h⟩
  · exact a
  · exact b
  · exact c
  change i.succ.succ.succ<3 at h
  omega

private theorem pulse {X : Nat → Row} {p : Plan} (f : p.Follows X)
    (h : p.Installed (X 0)) (t : Nat) :
    detector.fires (X t) ↔ ∃s,p.ask s=true ∧ p.pair=true ∧ t=s+8 ∧ X (s+8) 2=false := by
  rw [cells,(f.actual h _).center,Plan.fire]
  constructor
  · rintro ⟨a|⟨i,b,a,rfl⟩,_,m⟩
    · rw [(f.primary h a).2] at m
      contradiction
    exact ⟨_,a,b,rfl,m⟩
  rintro ⟨s,a,b,rfl,m⟩
  exact ⟨Or.inr ⟨_,b,a,rfl⟩,f.opened h a (fun i _ => (f.actual h i).center),m⟩

variable {w : Stock} {x : Row} {n : Nat} {q : Pair}
variable (g : (plan w).Installed x) (f : Edits)
include g

theorem fired (t : Nat) :
    detector.fires (trace w x f t) ↔
    ∃i p,w i=some p ∧ t=500*i+496 ∧ (f i).getD p.1=true ∧ p.2=true := by
  rw [pulse (follows _ _ _) g]
  constructor
  · rintro ⟨s,a,_,rfl,v⟩
    obtain ⟨i,p,k,l,o,rfl⟩ := (ask w _).mp a
    rw [decision g f l o,Bool.not_eq_false',Bool.and_eq_true,Bool.and_eq_true,
      decide_eq_true_iff] at v
    exact ⟨i,p,l,by unfold start;have := v.1.1;omega,v.1.2,v.2⟩
  rintro ⟨i,p,l,e,u,v⟩
  have z : port p 78 := Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  refine ⟨_,issue l z,rfl,by unfold start;omega,?_⟩
  rw [decision g f l z,u,v]
  rfl

theorem same (s : Nat) :
    detector.fires (trace w x f (s+16)) ↔ wake (column (trace w x f)) s := by
  rw [fired g f,alarms g f]
  apply exists_congr
  intro i
  apply exists_congr
  intro p
  rw [show (s+16=500*i+496)=(s=500*i+480) by apply propext;omega]

theorem raw (t : Nat) :
    detector.fires (run x t) ↔ ∃i,w i=some (true,true) ∧ t=500*i+496 := by
  rw [←ordinary w x,fired g]
  constructor
  · rintro ⟨i,⟨a,b⟩,l,e,u,v⟩
    change a=true at u
    change b=true at v
    exact ⟨i,by rw [u,v] at l;exact l,e⟩
  rintro ⟨i,l,e⟩
  exact ⟨i,_,l,e,rfl,rfl⟩

theorem eventually : detector.eventually x ↔ ∃i,w i=some (true,true) := by
  constructor
  · rintro ⟨t,h⟩
    obtain ⟨i,l,_⟩ := (raw g _).mp h
    exact ⟨i,l⟩
  rintro ⟨i,l⟩
  exact ⟨_,(raw g _).mpr ⟨i,l,rfl⟩⟩

end Rule30.DoubleRelay.Bobbin.Track.PulseGap.Slot
