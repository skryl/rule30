import Rule30.CompassQueueFlarePanelUnique

/-! The same encoder, clock, continuous alarm and physical veto
apply to every input of the three-rule source. The launch test
uses four adjacent sites and no state from the observer. -/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Panel
open Queue.Flare
open Queue.Flare.Cut (panel)
open Queue.Flare.Relay (program target atStep oneMore)
open Pulse (Word)
open Relay (Before FirstMark written output)

def sim : Simulation (@CTS.next program) target.marked panel where
  Rel s x := ∃ w j, Before w j ∧ s=atStep w j ∧ x=view w j
  finish := by
    rintro _ _ ⟨w,j,h,rfl,rfl⟩ m
    have d := Ribbon.markAt m
    obtain ⟨k,rfl⟩ : ∃ k,j=3*k+1 := ⟨j/3,by omega⟩
    exact ⟨0,(readAt h).2.2.2.2.2.mpr m⟩
  advance := by
    rintro _ _ ⟨w,j,h,rfl,rfl⟩ m
    have d := (cycle j).1
    refine ⟨clock (j+1)-clock j,by omega,⟨w,j+1,h.next m,?_,?_⟩,?_⟩
    · rw [atStep,atStep,oneMore]
    · rw [view,view,←run_add,Nat.add_sub_of_le (by omega)]
    intro t l
    rw [view,←run_add]
    exact noEarlier (h.next m) _ (by omega)

theorem initial (w : Word) : sim.Rel (CTS.initial program w) (code.row w) :=
  ⟨w,0,fun _ l => by omega,rfl,rfl⟩

theorem localized (w : Word) :
    panel.eventually (code.row w) ↔ Halts CTS.next target.marked (CTS.initial program w) :=
  (sim.correct (initial w)).symm

theorem functional {s r : CTS.Config program} {x : Row}
    (a : sim.Rel s x) (b : sim.Rel r x) : s=r := by
  obtain ⟨w,t,h,rfl,u⟩ := a
  obtain ⟨v,j,g,rfl,p⟩ := b
  obtain ⟨rfl,rfl⟩ := unique h g (u.symm.trans p)
  rfl

theorem immediate {s : CTS.Config program} {x : Row} (a : sim.Rel s x) :
    panel.fires x ↔ target.marked s := by
  obtain ⟨w,j,h,rfl,rfl⟩ := a
  by_cases m : target.marked (atStep w j)
  · have d := Ribbon.markAt m
    obtain ⟨k,rfl⟩ : ∃ k,j=3*k+1 := ⟨j/3,by omega⟩
    exact (readAt h).2.2.2.2.2
  have v := (cycle j).1
  exact iff_of_false (noEarlier (h.next m) _ (by omega)) m

theorem empty : ¬panel.eventually (code.row []) := by
  intro g
  obtain ⟨j,h⟩ := (localized []).mp g
  exact Ribbon.safeNil _ h

theorem accounting (w : Word) (j : Nat) :
    (atStep w j).tape=(w++written w j).drop j := by
  induction j with
  | zero => simp [atStep,written,iterateSource,Queue.Flare.Relay.start,CTS.initial]
  | succ j ih =>
    rw [show atStep w (j+1)=CTS.next (atStep w j) by rw [atStep,oneMore];rfl,
      written,←List.append_assoc,output,CTS.next]
    cases h : (atStep w j).tape with
    | nil =>
      have l := congrArg List.length ih
      rw [h,List.length_nil,List.length_drop] at l
      simp only [List.head?_nil,reduceCtorEq,if_false,List.append_nil]
      rw [h,List.drop_eq_nil_of_le (by omega)]
    | cons b v =>
      have z : j<(w++written w j).length := by
        by_cases r : j<(w++written w j).length
        · exact r
        rw [h,List.drop_eq_nil_of_le (by omega)] at ih;contradiction
      rw [List.drop_append_of_le_length (by omega),←List.drop_drop,←ih,h]
      cases b <;> simp

theorem symbols {w : Word} {k : Nat} (h : Before w (3*k+1)) :
    let j := 3*k+1
    let y := view w j
    (j<w.length → (!y 10)=(w[j]?).getD false) ∧
    (w.length≤j → (!y 10)=((written w j)[j-w.length]?).getD false) := by
  have q := (readAt h).2.2.2.2.1.symm
  rw [accounting,List.head?_drop] at q
  dsimp only
  exact ⟨fun l => by rwa [List.getElem?_append_left l] at q,
    fun l => by rwa [List.getElem?_append_right l] at q⟩

theorem generated {w : Word} {k : Nat} (m : FirstMark w (3*k+1))
    (l : w.length≤3*k+1) : (written w (3*k+1))[3*k+1-w.length]?=some true := by
  have g := m.2.2
  rwa [accounting,List.head?_drop,List.getElem?_append_right l] at g

theorem exact (w : Word) (t : Nat) :
    seen (code.row w) t ↔ ∃ k,FirstMark w (3*k+1) ∧ t=tickAt k := by
  rcases Ribbon.all w with ⟨p,_⟩|⟨i,m,_⟩
  · constructor
    · intro v
      obtain ⟨j,q⟩ := (localized w).mp ⟨_,v.1⟩
      exact False.elim (p j q)
    rintro ⟨k,g,_⟩
    exact False.elim (p _ g.2)
  constructor
  · intro v
    have a := (hit m).1
    refine ⟨i,m,?_⟩
    rcases Nat.lt_trichotomy t (tickAt i) with h|h|h
    · exact False.elim (a.2 _ h v.1)
    · exact h
    exact False.elim (v.2 _ h a.1)
  rintro ⟨k,f,rfl⟩
  exact (hit f).1

theorem certificate :
    ∃ e : Encoding, ∃ d : Detector, ∃ s : Simulation (@CTS.next program) target.marked d,
      (∀ w,s.Rel (CTS.initial program w) (e.row w)) ∧
      (∀ {a b x},s.Rel a x → s.Rel b x → a=b) ∧
      (∀ {a x},s.Rel a x → (d.fires x ↔ target.marked a)) ∧
      (∀ w,d.eventually (e.row w) ↔ Halts CTS.next target.marked (CTS.initial program w)) :=
  ⟨code,panel,sim,initial,fun a b => functional a b,fun a => immediate a,localized⟩

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Panel
