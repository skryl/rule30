import Rule30.CyclicScanHornRepairAlarm

/-! Exact output and alarm difference sets. The two edits are performed on fully generated, present words. Neither the initial data nor any western command changes. -/
namespace Rule30.CyclicScan.HornRepair
open HiddenTile.Holly
open HiddenTile.Holly.Home.Nine hiding yes blank
open Rotor.Front.Pair.Compass.Siren (flag Burst)
open Key Mode Edit Test
set_option Elab.async false

open Rotor.Front.Pair.Compass.Pulse (Word)

def lost (p : Nat) (e : Edit) (k : Nat) := k=atPop p e ∨ (e=nick ∧ k=firstPop p+9)
instance (p : Nat) (e : Edit) (k : Nat) : Decidable (lost p e k) := by
  unfold lost;infer_instance

theorem cleanFlag (p k : Nat) :
    push p (clean true) k=flag ↔ key p k=fire := by
  change send (key p k) yes=flag ↔ _
  cases key p k <;> decide

theorem quietPush (p k : Nat) : push p (clean false) k≠flag := by
  change send (key p k) no≠flag
  cases key p k <;> decide

theorem eliminates (p : Nat) (e : Edit) (k : Nat) :
    push p (patch e) k =
      if k=atPop p e then change e
      else if e=nick ∧ k=firstPop p+9 then [] else push p (clean true) k := by
  rw [push,revise]
  by_cases a : k=atPop p e
  · rw [if_pos a,if_pos a]
  rw [if_neg a,if_neg a]
  cases e with
  | skipTwin r => rw [if_neg (by rintro ⟨z,_⟩;contradiction)];rfl
  | nick =>
    by_cases b : k=firstPop p+9
    · subst k
      rw [if_pos ⟨rfl,rfl⟩,mode,if_pos (by omega),(recovers p).1]
      rfl
    rw [if_neg (by omega),mode]
    split
    · rename_i h
      have v : key p k≠boot ∧ key p k≠fire := by
        exact ⟨(injured p k h).1,fun q => b ((injured p k h).2.mp q)⟩
      change send (key p k) hurt=send (key p k) yes
      cases e : key p k <;> first | rfl | simp [e] at v
    rfl

theorem exactLoss (p : Nat) (e : Edit) (k : Nat) :
    push p (patch e) k=flag ↔ key p k=fire ∧ ¬lost p e k := by
  rw [eliminates,lost]
  split
  · rename_i h
    have q : change e≠flag := by cases e <;> intro z <;> contradiction
    exact iff_of_false q (fun a => a.2 (Or.inl h))
  split
  · rename_i h
    exact iff_of_false (by decide) (fun a => a.2 (Or.inr h))
  rw [cleanFlag]
  exact (and_iff_left (by exact fun z => z.elim (by assumption) (by assumption))).symm

theorem atDate (p : Nat) (s : Test) (k : Nat) :
    Signal p s (dateAt k) ↔ push p s k=flag := by
  constructor
  · rintro ⟨a,h,b⟩
    unfold dateAt anchor period at h
    rwa [show k=a by omega]
  exact fun h => ⟨k,rfl,h⟩

def Printed (x : Row) (p : Nat) (s : Test) (k : Nat) :=
  payload (picture x p s (writeTime k))=flag ∧ pins (picture x p s (writeTime k))=flag ∧
  detector.fires (picture x p s (dateAt k)) ∧ Vertical x p s (dateAt k)

variable {x : Row} {p : Nat} {s : Test}

theorem printed (g : Ready x p (sourceBit s)) (k : Nat) :
    Printed x p s k ↔ push p s k=flag := by
  have a := (here (s:=s) g k).writes
  rw [Printed,a.1,a.2.2.1,horizontal g,vertical g,atDate,and_self,and_self,and_self]

theorem diagnostic (g : Ready x p true) (e : Edit) :
    let t := writeTime (atPop p e)
    Display (run x t) flag ∧ run x t 5=true ∧ run x t 6=true ∧
    picture x p (patch e) t=switch e (run x t) ∧
    Display (picture x p (patch e) t) (change e) := by
  have a := (here (s:=clean true) g (atPop p e)).writes
  rw [(cleanFlag _ _).mpr (cuts p e).1] at a
  have b := (here (s:=patch e) g (atPop p e)).writes
  rw [eliminates,if_pos rfl] at b
  refine ⟨a,(a.2.2.2.1.mpr rfl).1,(a.2.2.2.1.mpr rfl).2,?_,b⟩
  dsimp only
  simp only [picture,if_neg (Nat.lt_irrefl _),Nat.sub_self]
  rfl

theorem alarmsAfter (g : Ready x p true) (e : Edit) (t : Nat) :
    detector.fires (picture x p (patch e) t) ↔
      detector.fires (run x t) ∧ t≠dateAt (atPop p e) ∧
        (e=nick → t≠dateAt (firstPop p+9)) := by
  change _ ↔ detector.fires (picture x p (clean true) t) ∧ _
  rw [horizontal (s:=patch e) g,horizontal (s:=clean true) g]
  constructor
  · rintro ⟨k,rfl,h⟩
    obtain ⟨f,j⟩ := (exactLoss p e k).mp h
    refine ⟨⟨k,rfl,(cleanFlag p k).mpr f⟩,?_,?_⟩
    · intro q
      unfold dateAt anchor period at q
      exact j (Or.inl (by omega))
    intro v q
    unfold dateAt anchor period at q
    exact j (Or.inr ⟨v,by omega⟩)
  rintro ⟨⟨k,rfl,h⟩,a,b⟩
  refine ⟨k,rfl,(exactLoss p e k).mpr ⟨(cleanFlag p k).mp h,?_⟩⟩
  rintro (rfl|⟨v,rfl⟩)
  · exact a rfl
  exact b v rfl

end Rule30.CyclicScan.HornRepair
