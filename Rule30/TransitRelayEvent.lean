import Rule30.TransitRelayMarker

/-!
A twelve-site moving word signals the exact scan that consumes
the gate result, with no timing test in the observer. The adjoining
cell reports which operation is being issued. The first report is
the immediate gate answer, even for operands whose scan is delayed.
-/
namespace Rule30.Transit.Relay
open Ruler (frame)

def event (x : Row) := beat x && !x 3 && !x 2 && !x 1

theorem event.same {x y : Row} (h : ∀ j≥0, x j=y j) :
    event x=event y ∧ done x=done y ∧ x 0=y 0 := by
  have a (n : Nat) : stamp x n=stamp y n := by
    unfold stamp
    congr 1
    funext i
    exact h _ (by omega)
  rw [event,event,beat,beat,done,done,a,a,h 1 (by decide),h 2 (by decide),
    h 3 (by decide),h 0 (by decide)]
  exact ⟨rfl,rfl,rfl⟩

namespace State
variable (s : State) (g : Gate)

theorem phase : s.rank g%4=s.bits.phase := by
  have h := s.bits.bounds.1
  have eq : (s.out g).phase=s.bits.phase := rfl
  rw [rank,Bits.slot,eq]
  omega

theorem active (k : Nat) :
    (s.iter g k).bits.active=true ↔ ∃ m, k=s.bits.wait+4*m := by
  rw [Bits.endPhase,← phase _ g,rank_iter]
  have a := s.phase g
  have b := s.bits.bounds.1
  unfold Bits.wait
  constructor
  · intro h;exact ⟨k/4,by omega⟩
  rintro ⟨m,h⟩;omega

theorem event_at (k : Nat) :
    event (frame (s.encode g) (delay g+3+256*k))=(s.iter g k).bits.active := by
  have a := ((s.markers g _).1).mpr ⟨k,rfl⟩
  have h := ((s.iter g k).ready g).merge.controls
  change (s.iter g k).scan g 4=true ∧ (s.iter g k).scan g 3= !(s.iter g k).bits.u ∧
    (s.iter g k).scan g 2=false ∧ (s.iter g k).scan g 1=(s.iter g k).bits.v ∧ _ at h
  rw [event,a,s.sample,h.2.1,h.2.2.1,h.2.2.2.1]
  simp [Bits.active]

/-- The marker is tested on every tick, including during evaluation. -/
theorem detects (t : Nat) :
    event (frame (s.encode g) t)=true ↔ ∃ m, t=time g s.bits+1024*m := by
  constructor
  · intro h
    have a := h
    simp only [event,Bool.and_eq_true] at a
    obtain ⟨k,rfl⟩ := (s.markers g t).1.mp a.1.1.1
    rw [event_at,s.active] at h
    obtain ⟨m,b⟩ := h
    exact ⟨m,by unfold time;omega⟩
  rintro ⟨m,rfl⟩
  rw [show time g s.bits+1024*m=delay g+3+256*(s.bits.wait+4*m) by unfold time;omega,
    event_at,s.active]
  exact ⟨m,rfl⟩

theorem first :
    let t := time g s.bits
    (∀ k<t, event (frame (s.encode g) k)=false) ∧
    event (frame (s.encode g) t)=true ∧
    (!frame (s.encode g) t 0)=s.result g 0 ∧
    (s.iter g (s.bits.wait+1)).high=s.high+(s.result g 0).toNat := by
  refine ⟨fun k lt => ?_,(s.detects g _).mpr ⟨0,by omega⟩,?_,?_⟩
  · apply Bool.eq_false_iff.mpr
    intro h
    obtain ⟨m,e⟩ := (s.detects g _).mp h
    omega
  · have h := (s.release g).2.1
    rw [h,Bool.not_not]
    exact (congrArg Bits.t (s.gate g).2.2.1).symm
  rw [s.commits,(s.gate g).2.2.2]
  rfl

end State

/-- Isolate the three literal inputs. No restriction on the
lower tape is needed to evaluate the gate or issue its result. -/
theorem Ready.issue {x : Row} {g : Gate} {d : Bits} (r : Ready x g d) :
    (∀ t, event (frame x t)=true ↔ ∃ m, t=time g d+1024*m) ∧
    (!frame x (time g d) 0)=(d.t ^^ eval g d.u d.v) := by
  let s := State.mk d 0
  have e : ∀ j≥0, x j=s.encode g j := fun j hi =>
    (Panel.cell r _ hi).trans ((Panel.cell (s.ready g) _ hi).symm)
  have a (t : Nat) := event.same (Ruler.same e t)
  refine ⟨fun t => ?_,?_⟩
  · rw [(a _).1,s.detects]
  rw [(a _).2.2]
  exact (s.first g).2.2.1.trans (s.gate g).2.2.2

end Rule30.Transit.Relay
