import Rule30.CompassBellCrestPaddedRead

/-!
A complete Plan.Target.Construction for all phase-aligned programs
and every input, including the empty input. Either fixed detector
can be used alone. There is no universal-program assumption.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Padded
open Pulse (Word)
open Plan (Target)
open Aligned (Fits Before frame)
open Ribbon (trigger)

def Rel (p : Target) (s : p.Frame) (x : Row) :=
  ∃ w d,Before p (p.start w) d ∧ s=frame p (p.start w) d ∧ x=scene p w d

def detector (upper : Bool) := if upper then trigger else Relay.alarm

variable {p : Target}

def construction (a : Fits p) (upper : Bool) : p.Construction (id : Word → Word) where
  enc := code p
  det := detector upper
  Rel := Rel p
  init := by
    intro w
    refine ⟨w,0,fun _ l => by omega,rfl,?_⟩
    rw [scene,Scope.scene,origin,Nat.mul_zero,run]
    rfl
  read := read p
  complete := by
    rintro _ _ ⟨w,d,h,rfl,rfl⟩
    exact ⟨_,complete a h (Nat.le_refl _)⟩
  sound := by
    rintro _ _ ⟨w,d,h,rfl,rfl⟩ R v e
    rcases sound a h R with g|g
    · exact Option.some.inj (e.symm.trans g)
    rw [e] at g;contradiction
  ticks := ticks p
  positive := positive p
  hit := by
    rintro _ _ ⟨w,d,h,rfl,rfl⟩ m
    obtain ⟨j,l,u,v⟩ := now a ⟨h,m⟩
    cases upper
    · exact ⟨j+29,by omega,v⟩
    exact ⟨j,by omega,u⟩
  advance := by
    rintro _ _ ⟨w,d,h,rfl,rfl⟩ m
    have v := h.next m
    refine ⟨⟨w,d+1,v,(Aligned.more ..).symm,?_⟩,?_⟩
    · rw [scene,scene,Scope.scene,Scope.scene,←run_add,period]
    intro j l
    rw [scene,Scope.scene,←run_add]
    have g := clear a v (t:=286*offset p w d+j) (by rw [←period];omega)
    cases upper
    · exact g.2
    exact g.1

theorem exact (a : Fits p) (w : Word) :
    (trigger.eventually ((code p).row w) ↔
      Halts CTS.next p.marked (CTS.initial p.prog w)) ∧
    (Relay.alarm.eventually ((code p).row w) ↔
      Halts CTS.next p.marked (CTS.initial p.prog w)) :=
  ⟨((construction a true).correct w).symm,((construction a false).correct w).symm⟩

theorem certificate (upper : Bool) :
    ∀ p : Target, Fits p →
      ∃ c : p.Construction (id : Word → Word),
        c.det=detector upper ∧ c.enc=code p ∧ c.read=read p ∧ c.ticks=ticks p ∧
        ∀ w, c.det.eventually (c.enc.row w) ↔
          Halts CTS.next p.marked (CTS.initial p.prog w) :=
  fun _ a => ⟨construction a upper,rfl,rfl,rfl,rfl,fun w => ((construction a upper).correct w).symm⟩

theorem direct {w : Word} {i : Nat} (v : i<(requests p w).length)
    (e : ∀ j<i,(requests p w)[j]?≠some true) :
    let x := run ((code p).row w) (11+286*i)
    x 17=(requests p w)[i] ∧
    trigger.fires (Ribbon.setHead x true) ∧ Queue.Flare.first (Ribbon.setHead x true) 29 ∧
    (∀ j<11, ¬trigger.fires (run (Ribbon.setHead x false) j)) ∧
    (∀ j<40, ¬Queue.Flare.lit (run (Ribbon.setHead x false) j)) := by
  let x := run ((code p).row w) (11+286*i)
  let y := run (Ribbon.code.row (address p w)) (11+286*i)
  have u : (address p w).length=3*((requests p w).length+w.length) := Aligned.size _ _
  have m (j : Int) (l : j≤17) : x j=y j := by
    unfold x y
    rw [encoded,Ribbon.encoded]
    exact light_cone (fun k _ _ => Scope.agrees _ _ (by unfold Scope.stop;omega))
  have h := Ribbon.valid (Aligned.active (w:=w) e)
  rw [Ribbon.snapshot,show Ribbon.clock (3*i+1)=11+286*i by unfold Ribbon.clock;omega] at h
  have r : Queue.Flare.Port.Ready x 9 := by
    constructor
    · intro j l
      rw [m _ (by omega)]
      exact h.1 j l
    have g : Center.Reverse.word x 9 8=Center.Reverse.word y 9 8 :=
      Scope.sameWord (fun k a => m _ (by omega))
    exact g.trans h.2
  refine ⟨?_,(Ribbon.high r).1,(Ribbon.high r).2,Ribbon.low r⟩
  have d := (Aligned.direct (w:=w) e).1
  rw [List.getElem?_eq_getElem v] at d
  exact (m 17 (by decide)).trans d

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Padded
