import Rule30.TagRelayDialSparse
import Rule30.TagRelayVetoDial

/-! Executable phase and status recovery. The only input is one
period of samples. The sampler receives no clock or tape information. -/
namespace Rule30.TagRelay.Dial
open HiddenTile.Holly HiddenTile.Holly.Home

def threeLow (w : Block) (p : Nat) :=
  !(cycle w (p+390) || cycle w (p+431) || cycle w (p+440))

def check (w : Block) (p : Nat) :=
  !cycle w p && threeLow w p && threeLow w (p+17877) &&
    (List.range 171).all (fun j => cycle w (p+101*(j+1)))

def search (w : Block) := (List.range period).find? (check w)
def scan (w : Block) : Option (Nat × Bool) :=
  (search w).map (fun p => ((period+902-p)%period,flag w p))

variable {x : Column} {s : Nat → Value} {d n z : Nat}

theorem checks (w : Block) (p : Nat) : check w p=true ↔ sparse (cycle w) p := by
  simp [check,threeLow,sparse,triple,List.all_eq_true,and_assoc]

theorem Segment.matching (g : Segment x s d n) (l : d≤16454) (b : within d n z) :
    ∃p,search (read x z)=some p ∧ agrees (read x z) p := by
  cases h : search (read x z) with
  | none =>
    obtain ⟨p,u,_⟩ := g.unique l b
    rw [g.clock l b] at u
    rw [search,List.find?_eq_none] at h
    exact False.elim (h p (List.mem_range.mpr u.1)
      ((checks _ _).mpr ((g.mask l b p).mpr u.2)))
  | some p =>
    have a := List.mem_range.mp (List.mem_of_find?_eq_some h)
    have v := (checks _ _).mp (List.find?_some h)
    exact ⟨p,rfl,(g.clock l b p).mpr ⟨a,(g.mask l b p).mp v⟩⟩

theorem Segment.decode (g : Segment x s d n) (l : d≤16454) (b : within d n z) :
    scan (read x z)=some ((period-d+z)%period,decide (s (index d z)=4)) := by
  obtain ⟨p,u,v⟩ := g.matching l b
  have a := (g.clock l b p).mp v
  have q : flag (read x z) p=true ↔ s (index d z)=4 := by
    rw [←g.recover l b]
    refine ⟨fun e => ⟨p,v,e⟩,?_⟩
    rintro ⟨t,w,h⟩
    obtain ⟨m,_,e⟩ := g.unique l b
    rwa [show p=t from (e _ v).trans (e _ w).symm]
  have f : flag (read x z) p=decide (s (index d z)=4) := by
    apply Bool.eq_iff_iff.mpr
    rwa [decide_eq_true_eq]
  rw [scan,u,Option.map,f,show (period+902-p)%period=(period-d+z)%period by
    unfold period at *;omega]

theorem execute {r t : Nat} {a b : Bool}
    (l : 78+Veto.endTime r t≤z) :
    scan (block (run (Veto.Pins.board r t a b)) z)=
      some ((period-78+z)%period,Veto.alert a b) := by
  have g := station (Veto.Pins.loaded r t a b) z
  rw [block,g.decode (by decide) (by unfold within period;omega),Veto.stateAt]
  have e : decide (Veto.reg r t a b (index 78 z)=4)=Veto.alert a b := by
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq,Veto.flagged,and_iff_right (by
      unfold Veto.endTime Veto.done index period at *;omega)]
  rw [e]

end Rule30.TagRelay.Dial
