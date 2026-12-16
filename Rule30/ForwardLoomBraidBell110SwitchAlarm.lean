import Rule30.ForwardLoomBraidBell110SwitchReturn

namespace Rule30.ForwardLoom.Braid.Bell110Dock.Switch
open Rule30.HiddenTile
open Pulse110 (Phase stored)
open Bell110 (Ready lap stage allowed)
open Rule30.Packet (Has agree)
open Routing.Op (LeftEq readied)

variable {x : Row} {f : Feed} {s : Phase} {n t : Nat}

theorem Live.crossing (h : Live x f n s) (i : Nat) (l : i<1970) :
    (notes (f n)).testBit i=run x (68971+i) sensor := by
  let z := suffix (f (n+1)) (supply f (n+1+1))
  have p : LeftEq (supply f (n+1)) (fixed z) := installed f _
  have q := (Cert.checked (programSafe _) (verified _) (prepared h.round p) (endWord z)).2 i l
  rw [approach,view_run,←run_add,view] at q
  exact q

theorem Live.local (h : Live x f n s) (l : t<period) :
    mark x t ↔ t=1321 ∧ s=.rise := by
  by_cases a : t<69013
  · exact h.round.early a
  refine iff_of_false ?_ (by omega)
  intro g
  apply clear (f n) (t-68971) (by unfold period at l;omega)
  intro j
  rw [h.crossing _ (by unfold period at l;omega),show 68971+(t-68971+j.val)=t+j.val by omega]
  exact g j

theorem Live.vertical (h : Live x f 0 s) (t : Nat) :
    mark x t ↔ t%period=1321 ∧ state f s (t/period)=.rise := by
  rw [localAt x t]
  exact (h.after (t/period)).local (Nat.mod_lt _ (by decide))

theorem Live.spatial (h : Live x f 0 s) (t : Nat) :
    Cert.detector.fires (run x t) ↔ mark x t := by
  refine ⟨Cert.implies,?_⟩
  intro v
  obtain ⟨e,r⟩ := (h.vertical t).mp v
  have a := (h.after (t/period)).round
  rw [r] at a
  have z := a.shows
  rwa [←run_add,show period*(t/period)+1321=t by rw [←e,Nat.div_add_mod]] at z

theorem Live.alarm (h : Live x f 0 s) (t : Nat) :
    Cert.detector.fires (run x t) ↔ ∃k,t=period*k+1321 ∧ state f s k=.rise := by
  rw [h.spatial,h.vertical]
  constructor
  · rintro ⟨u,v⟩
    exact ⟨t/period,by rw [←u,Nat.div_add_mod],v⟩
  rintro ⟨k,rfl,v⟩
  rw [Nat.mul_add_div (by decide : 0<period),Nat.div_eq_of_lt (by decide : 1321<period),
    Nat.add_zero,Nat.mul_add_mod,Nat.mod_eq_of_lt (by decide : 1321<period)]
  exact ⟨rfl,v⟩

theorem eventual (f : Feed) (s : Phase) (east : Row) :
    Cert.detector.eventually (board f s east) ↔ ∃k,state f s k=.rise := by
  constructor
  · rintro ⟨t,h⟩
    obtain ⟨k,_,w⟩ := ((initial f s east).alarm t).mp h
    exact ⟨k,w⟩
  rintro ⟨k,w⟩
  exact ⟨_,((initial f s east).alarm _).mpr ⟨k,rfl,w⟩⟩

theorem reached (f : Feed) (s : Phase) (k : Nat) :
    state f s (k+1)=.rise ↔ state f s k=.rise ∨ f k=.trip ∧ state f s k=.high := by
  rw [state]
  cases f k <;> cases state f s k <;> decide

theorem trigger (f : Feed) (s : Phase) (east : Row) (g : s≠.rise) :
    Cert.detector.eventually (board f s east) ↔ ∃k,f k=.trip ∧ state f s k=.high := by
  rw [eventual]
  constructor
  · rintro ⟨k,h⟩
    induction k with
    | zero => exact False.elim (g h)
    | succ k ih =>
      rcases (reached f s k).mp h with v|v
      · exact ih v
      exact ⟨k,v⟩
  rintro ⟨k,w⟩
  exact ⟨k+1,(reached f s k).mpr (.inr w)⟩

end Rule30.ForwardLoom.Braid.Bell110Dock.Switch
