import Rule30.CouplerLeadPanel

/-! The receiver sees the implication result on a fixed schedule.
On the surviving branch it can react to later tests. -/
namespace Rule30.Coupler.Wicket.Lead
open Rotor.Front.Pair.Compass.Queue.Flare
open QueueVeto.FuseTrack.History (Spot Edge)
open QueueVeto.FuseLine (First live pulse)
open Center.Reverse (word short crop)
open Center (word_bit)
set_option maxRecDepth 8192
set_option maxHeartbeats 420000
set_option Elab.async false
open TrackFront (Reports mark absent)

set_option exponentiation.threshold 4096

variable {x : Row} {a i : Int} {k t : Nat}
variable {u v : Bool}

theorem Panel.arrival (h : Panel x a u v) (s : i+14≤a) (l : (2-a+i)%13=1)
    (r : (u || !v)=true) :
    ∃t : Nat,↑t=2*(a-i)+29 ∧ First x i t ∧ live (run x t) i := by
  obtain ⟨j,b,g⟩ := timed h.start s l (h.fires.mpr r)
  exact ⟨j,by omega,g⟩

theorem Panel.quiet (h : Panel x a u v) (s : i+14≤a) (l : (2-a+i)%13=1)
    (r : (u || !v)=false) (b : ↑t<2*(a-i)+40) : ¬pulse x i t := by
  by_cases e : ∃j,Low x a j
  · obtain ⟨k,f⟩ := firstLow e
    have j : ¬k<2 := fun y => h.waits _ y f.1
    have k₂ : k≠2 := fun z => Bool.false_ne_true (r.symm.trans (h.fires.mp (z ▸ f)))
    obtain ⟨p,d,g,_⟩ := timed h.start s l f
    exact g.2 _ (by omega)
  exact absent l (fun j _ => Wicket.quiet h.start (fun m y => e ⟨m,y⟩) j (by omega))

theorem Panel.detector (h : Panel x a u v) (s : i+14≤a) (l : (2-a+i)%13=1) :
    (∃t : Nat,↑t<2*(a-i)+40 ∧ pulse x i t) ↔ (u || !v)=true := by
  constructor
  · rintro ⟨j,d,p⟩
    cases e : u || !v with
    | false => exact False.elim (h.quiet s l e d p)
    | true => rfl
  intro e
  obtain ⟨j,d,p,_⟩ := h.arrival s l e
  exact ⟨j,by omega,p.1⟩

theorem Panel.off (h : Panel x a u v) (s : i+14≤a) (l : (2-a+i)%13=1)
    (r : (u || !v)=true) {m : Nat} (d : admissible m=true)
    (b : ↑t<2*(a-i)+29) : ¬pulse (edit (run x 11) a m) i t :=
  removed h.start (k:=0) (h.fires.mpr r) d s l b

end Rule30.Coupler.Wicket.Lead
