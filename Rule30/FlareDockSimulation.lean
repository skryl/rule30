import Rule30.FlareDockAlarm

namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Intercept.Dock
open Mill (base point Station Arrival First trace double event slide delta incoming)
open Mill.Socket (bare Quiet)
set_option Elab.async false

open Prefix (alarm)
def Track (c : Cfg) (x : Row) (j : Nat) (p : Int) :=
  ∃ m v, 0<m ∧ (v=true → j≤slot m) ∧ c=state m v j ∧
    x=run (launch m v) (tickAt j) ∧ p=port (launch m v) j

variable {c : Cfg} {x : Row} {j : Nat} {p : Int}

theorem Track.readout (h : Track c x j p) (l : ¬CTS.halted c) :
    c.tape.head?=some (phase p ^^ x p) := by
  obtain ⟨m,v,u,a,rfl,rfl,rfl⟩ := h
  apply everyHead m j u v
  intro f
  rcases Nat.eq_or_lt_of_le (a f) with e|e
  · subst v;subst j;exact False.elim (l (exactEmpty u).1)
  exact e

theorem Track.step (h : Track c x j p) (l : ¬CTS.halted c) :
    Track (CTS.next c) (run x 572) (j+1) (Dock.step x p) ∧
      ∀ i<572, ¬alarm.fires (run x i) := by
  obtain ⟨m,v,u,a,rfl,rfl,rfl⟩ := h
  have g (f : v=true) : j<slot m := by
    rcases Nat.eq_or_lt_of_le (a f) with e|e
    · subst v;subst j;exact False.elim (l (exactEmpty u).1)
    exact e
  constructor
  · refine ⟨m,v,u,g,(next m v j).symm,?_,rfl⟩
    rw [←run_add,show tickAt j+572=tickAt (j+1) by unfold tickAt;omega]
  intro i hi
  rw [←run_add]
  cases v
  · exact clearLamp m _
  have b := g rfl
  exact (lights m).2 _ (by unfold tickAt;omega)

theorem Track.done (h : Track c x j p) (l : CTS.halted c) :
    p=21 ∧ alarm.fires (run x 40) ∧ ∀ i<40,¬alarm.fires (run x i) := by
  obtain ⟨m,v,u,a,rfl,rfl,rfl⟩ := h
  have b : v=true := (language u v).mp ⟨j,l⟩
  subst v
  have q : j=slot m := Nat.le_antisymm (a rfl) (Nat.le_of_not_lt (fun t => alive u true j (fun _ => t) l))
  subst j
  rw [returnAt m _ (by unfold turn slot;omega) (by omega),Nat.sub_self,←run_add]
  refine ⟨rfl,(lights m).1,?_⟩
  intro i hi
  rw [←run_add]
  exact (lights m).2 _ (by omega)

def simulation : Simulation (@CTS.next table) CTS.halted alarm where
  Rel c x := ∃ j p,Track c x j p
  finish := by
    rintro c x ⟨j,p,r⟩ l
    exact ⟨40,(r.done l).2.1⟩
  advance := by
    rintro c x ⟨j,p,r⟩ l
    have a := r.step l
    exact ⟨572,by decide,⟨_,_,a.1⟩,a.2⟩

theorem initial {m : Nat} (h : 0<m) (v : Bool) :
    Track (beginAt (input m v)) (code.row (input m v)) 0 (-265) := by
  rw [encoded h v]
  exact ⟨m,v,h,by omega,rfl,rfl,rfl⟩

theorem correct {m : Nat} (h : 0<m) (v : Bool) :
    Halts CTS.next CTS.halted (beginAt (input m v)) ↔ alarm.eventually (code.row (input m v)) :=
  simulation.correct ⟨_,_,initial h v⟩

theorem Track.functional {d : Cfg} {q : Int} (h : Track c x j p) (g : Track d x j q) :
    c=d ∧ p=q := by
  obtain ⟨m,v,_,a,rfl,rfl,rfl⟩ := h
  obtain ⟨n,w,_,b,rfl,e,rfl⟩ := g
  obtain ⟨rfl,rfl⟩ := unique a b e
  exact ⟨rfl,rfl⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Intercept.Dock
