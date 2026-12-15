import Rule30.TwoReachEastPhase

/-!
A unary magnitude with a fixed periodic left background, a blank
right exterior and a finite east patch. Five low slots advance the
magnitude. Its low two bits are readable at fixed moving sites.
A bounded reader of the rest of the magnitude uses only the first
radius(15H) east sites, even after arbitrary synchronized aging.
-/
namespace Rule30.Two.Reach.East
open Recurrent (frame frame_add ground)
open Packet Routing.Op
open Dial (Ready phase tap)

def seed : Row := fun i =>
  if i<0 then rotations.tape i else if i<537 then (Dial.word 0).testBit i.toNat else false

def counter (n : Nat) := frame seed (15*n)

theorem initial : Ready seed 0 := by
  refine ⟨fun _ e => if_pos e,?_⟩
  intro i hi
  rw [seed,if_neg (by omega),if_pos (by omega),Int.zero_add,show (i:Int).toNat=i by omega]

theorem ready (n : Nat) : Ready (counter n) (phase n) := by
  have h := initial.advance n
  rw [Fin.zero_add] at h
  exact h

/-- One autonomous transition is 195 raw Rule 30 ticks and a shift of 90. -/
theorem advance (n k : Nat) : frame (counter n) (15*k)=counter (n+k) := by
  rw [counter,counter,← frame_add,Nat.mul_add]

theorem increment (n : Nat) (i : Int) :
    run (counter n) 195 (i-90)=counter (n+1) i := congrFun (advance n 1) i

theorem right (n : Nat) (i : Int) (h : 537+285*(n:Int)≤i) : counter n i=false := by
  have v : run seed (13*(15*n)) (i-6*↑(15*n:Nat))=
      run (fun _ => false) (13*(15*n)) (i-6*↑(15*n:Nat)) := by
    apply light_cone
    intro j lo _
    rw [seed,if_neg (by omega),if_neg (by omega)]
  have z (k : Nat) : run (fun _ => false) k=(fun _ => false) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [run,ih];rfl
  rw [counter,frame,v,z]

def encoding (n : Nat) := Feedback.patch Feedback.period (fun _ => -12418)
  (fun _ => 12418+537+285*n) (fun _ => counter n)

theorem encoded (n : Nat) : (encoding n).row []=counter n := by
  apply Feedback.patched
  · intro i h
    change i < -12418 at h
    rw [(ready n).west i (by omega)]
    change Feedback.period.read (-12418-i-1).toNat=Feedback.Five.Dwell.profile i
    rw [Feedback.Five.Dwell.profile,if_pos (by omega),ground,if_pos (by omega)]
    simp only [Period.read,Feedback.period,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
    congr 1
    omega
  intro i h
  change -12418+↑(12418+537+285*n:Nat)≤i at h
  exact right _ _ (by omega)

theorem geometry (n : Nat) : (encoding n).start []= -12418 ∧
    ((encoding n).data []).length=12418+537+285*n :=
  ⟨rfl,List.length_ofFn⟩

theorem flag (n k : Nat) (table : Fin 16) :
    run ((encoding n).row []) (195*k) (↑(tap table)-90*(k:Int))=
      table.val.testBit ((n+k)%4) := by
  have f := (ready (n+k)).flag table
  rw [← advance,frame,show 13*(15*k)=195*k by omega,
    show 6*↑(15*k:Nat)=90*(k:Int) by omega] at f
  rw [encoded]
  exact f

theorem low (n k : Nat) :
    run (counter n) (195*k) (212-90*(k:Int))=decide ((n+k)%2=1) := by
  have g := flag n k 10
  rw [encoded] at g
  have h : ∀ i : Fin 4, (10:Nat).testBit i.val=decide (i.val%2=1) := by decide +kernel
  exact g.trans ((h (phase (n+k))).trans (by unfold phase;dsimp;rw [show (n+k)%4%2=(n+k)%2 by omega]))

theorem high (n k : Nat) :
    run (counter n) (195*k) (529-90*(k:Int))=decide ((n+k)%4≥2) := by
  have g := flag n k 12
  rw [encoded] at g
  have h : ∀ i : Fin 4, (12:Nat).testBit i.val=decide (i.val≥2) := by decide +kernel
  exact g.trans (h (phase (n+k)))

theorem zero_pair (n k : Nat) :
    run (counter n) (195*k) (510-90*(k:Int))=true ↔ (n+k)%4=0 := by
  have g := flag n k 1
  rw [encoded] at g
  have h : ∀ i : Fin 4, (1:Nat).testBit i.val=true ↔ i.val=0 := by decide +kernel
  change run (counter n) (195*k) (↑(tap 1)-90*(k:Int))=true ↔ _
  rw [g]
  exact h (phase (n+k))

theorem common (n m : Nat) (i : Int) (l : i<212) : counter n i=counter m i := by
  by_cases u : i<0
  · exact ((ready n).west i u).trans ((ready m).west i u).symm
  have same : ∀ q : Dial.Phase, agree 212 (Dial.word q) (Dial.word 0)=true := by
    decide +kernel
  have read (k : Nat) := (ready k).east.replace (m:=212) (by decide) (same _) i.toNat (by omega)
  have e := (read n).symm.trans (read m)
  rwa [show (0:Int)+↑i.toNat=i by omega] at e

/-- The displacement controls the right observation bound. There is
no dependence on the amount of time already elapsed. -/
theorem differs (n : Nat) {p : Nat} (h : 0<p) :
    ∃ i : Nat, 212≤i ∧ i<radius (15*p) ∧ counter (n+p) i≠counter n i := by
  obtain ⟨i,l,v⟩ := Stock.separates initial.west (15*n) (show 0<15*p by omega)
  rw [← Nat.mul_add] at v
  exact ⟨i,Nat.le_of_not_lt (fun g => v (common _ _ _ (by omega))),l,v⟩

theorem recover (k : Nat) {n h : Nat} (l : n≤h) :
    decode seed (15*k) (15*h) (frame (counter n) (15*k))=some (15*n) := by
  rw [advance,Nat.add_comm n k,counter,Nat.mul_add]
  exact Stock.read initial.west _ (by omega)

end Rule30.Two.Reach.East
