import Rule30.DoubleTapeStationClock

/-! One contiguous word, at the same sites on every tick, detects
exactly the enabled zero branches of the recurrent NAND station. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Station
open Ruler
set_option Elab.async false

def detector (n : Nat) : Detector :=
  ⟨-↑(n+1:Nat),List.ofFn (fun i : Fin (n+1) =>
    initial false true false (-↑(n+1:Nat)+i.val)),by simp⟩

def alarm := detector 307

variable {x : Row} {s : Script} {i n t : Nat} {q : Bool}

theorem detector.matching (n : Nat) :
    (detector n).fires x ↔ ∀ j : Int, -↑(n+1:Nat)≤j → j<0 → x j=initial false true false j := by
  constructor
  · intro a j lo hi
    have e := a ⟨(j+↑(n+1:Nat)).toNat,by simp [detector];omega⟩
    simp only [detector,List.get_eq_getElem,List.getElem_ofFn] at e
    rwa [show -↑(n+1:Nat)+↑(j+↑(n+1:Nat)).toNat=j by omega] at e
  intro u j
  have v := j.isLt
  simp only [detector,List.length_ofFn] at v
  simp only [detector,List.get_eq_getElem,List.getElem_ofFn]
  exact u _ (by omega) (by omega)

theorem alarm.matching :
    alarm.fires x ↔ ∀ j : Int, -308≤j → j<0 → x j=initial false true false j :=
  detector.matching 307

theorem alarm.hit : alarm.fires x ↔ Drive x true ∧ Mode x false := by
  rw [alarm.matching]
  constructor
  · intro h
    constructor
    · intro i lo hi
      rw [h i lo (by omega),initial,if_pos hi];rfl
    intro i hi
    change i<5 at hi
    rw [h _ (by omega) (by omega),initial,if_neg (by omega),
      show (-5+↑i+5:Int).toNat=i by omega]
  rintro ⟨d,g⟩ i lo hi
  rw [initial]
  split
  · exact d _ lo (by assumption)
  have u := g (i+5).toNat (by change _<5;omega)
  rwa [show (-5:Int)+↑(i+5).toNat=i by omega] at u

theorem Live.stamp (h : Live x s i q) :
    alarm.fires x ↔ s i=true ∧ q=false := by
  rw [alarm.hit]
  obtain ⟨a,g⟩ := h.2
  constructor
  · rintro ⟨d,f⟩
    exact ⟨h.drive.read.1.symm.trans d.read.1,g.read.1.symm.trans f.read.1⟩
  rintro ⟨e,rfl⟩
  have d := h.drive
  rw [e] at d
  refine ⟨d,?_⟩
  cases a <;> exact g

theorem Live.quiet (h : Live x s i q) (pos : 0<t) (lt : t<303) :
    ¬alarm.fires (run x t) := by
  intro alarmed
  obtain ⟨d,f⟩ := alarm.hit.mp alarmed
  by_cases early : t≤151
  · obtain ⟨_,g⟩ := h.2
    exact Bool.false_ne_true (h.drive.separate g pos early d).1.symm
  have v := h.next.drive
  rw [show 303=t+(303-t) by omega,run_add] at v
  have e := (d.separate f (by omega) (by omega) v).2
  exact Bool.false_ne_true e.symm

theorem Live.detect (h : Live x s 0 q) (t : Nat) :
    alarm.fires (run x t) ↔ ∃ n, t=303*n ∧ s n=true ∧ state s q n=false := by
  constructor
  · intro a
    have u := h.advance (t/303)
    by_cases e : t%303=0
    · have eq : t=303*(t/303) := by omega
      exact ⟨t/303,eq,u.stamp.mp (by rwa [←eq])⟩
    apply False.elim
    apply u.quiet (t:=t%303) (by omega) (by omega)
    rwa [←run_add,show 303*(t/303)+t%303=t by omega]
  rintro ⟨n,rfl,e,b⟩
  exact (h.advance n).stamp.mpr ⟨e,b⟩

def offset (q : Bool) := if q then 303 else 0

theorem Live.count (h : Live x high 0 q) (t : Nat) :
    alarm.fires (run x t) ↔ ∃ n, t=606*n+offset q := by
  rw [h.detect]
  constructor
  · rintro ⟨k,rfl,_,v⟩
    refine ⟨k/2,?_⟩
    by_cases even : k%2=0
    · rw [show k=2*(k/2) by omega,(state.high q _).1] at v
      rw [v,offset];simp;omega
    rw [show k=2*(k/2)+1 by omega,(state.high q _).2] at v
    cases q <;> simp [offset] at * <;> omega
  rintro ⟨k,rfl⟩
  cases q
  · exact ⟨2*k,by unfold offset;simp;omega,rfl,(state.high _ _).1⟩
  exact ⟨2*k+1,by unfold offset;simp;omega,rfl,(state.high _ _).2⟩

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Station
