import Rule30.CyclicScanHornRepairQueue

/-! Except for a nicked 0010 at the first return, the surviving queue is an exact train of flags. Either change costs one copy. The train still grows without bound. -/
namespace Rule30.CyclicScan.HornRepair
open Rotor.Front.Pair.Compass
open Rotor.Front.Pair.Compass.Siren
open Pulse (Word)
set_option Elab.async false

open Edit Test

def count : Test → Nat → Nat
  | clean _,n => n+1
  | patch nick,n => n
  | patch (skipTwin r),n => if n≤r then n+1 else n

def tailAt (p n : Nat) := date p+2+n

def retained (s : Test) (n : Nat) :=
  if s=patch nick ∧ n=0 then chip else render (train (count s n))

theorem addFlag (n : Nat) :
    render (train n)++flag=render (train (n+1)) := by
  rw [rear,join]
  rfl

theorem twoFlags (n : Nat) :
    render (train n)++(flag++flag)=render (train (n+2)) := by
  rw [←List.append_assoc,addFlag,addFlag]

theorem repeatBlock (p : Nat) (s : Test) (n : Nat) (u : sourceBit s=true) :
    ∃a b v, block p s (tailAt p n)=(a,b) ∧ retained s n=a++v ∧
      retained s (n+1)=v++b := by
  by_cases h : s=patch nick ∧ n=0
  · obtain ⟨rfl,rfl⟩ := h
    exact ⟨chip,flag,[],nicked p,rfl,rfl⟩
  rw [retained,if_neg h,retained,if_neg (by omega)]
  by_cases z : s=patch (skipTwin n)
  · subst s
    refine ⟨flag,flag,render (train n),lone p n,?_,?_⟩
    · rw [count,if_pos (by omega),more]
      rfl
    rw [count,if_neg (by omega),addFlag]
  have d : 0<count s n ∧ count s (n+1)=count s n+1 := by
    rcases s with b|(_|r)
    · simp [count]
    · have t : n≠0 := fun f : n=0 => h ⟨rfl,f⟩
      exact ⟨Nat.pos_of_ne_zero t,rfl⟩
    have g : r≠n := by intro e;subst r;contradiction
    simp only [count]
    split <;> split <;> omega
  obtain ⟨m,v⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt d.1)
  have a : block p s (tailAt p n)=(flag,flag++flag) := by
    refine twins p s _ (by unfold tailAt;omega) u ?_ ?_
    · unfold tailAt
      intro e
      have t : n≠0 := fun f : n=0 => h ⟨e,f⟩
      omega
    intro r e g
    unfold tailAt at g
    have f : r=n := by omega
    exact z (f ▸ e)
  rw [d.2,v]
  refine ⟨flag,flag++flag,render (train m),a,?_,(twoFlags _).symm⟩
  rw [more]
  rfl

theorem growth (p : Nat) (s : Test) (u : sourceBit s=true) (n : Nat) :
    queue p s (4*tailAt p n)=retained s n := by
  induction n with
  | zero =>
    rw [tailAt,Nat.add_zero,firstReturn p s u]
    rcases s with b|(_|r) <;> first | rfl | simp [launch,retained,count];rfl
  | succ n ih =>
    obtain ⟨a,b,v,e,g,f⟩ := repeatBlock p s n u
    rw [f]
    exact progress e _ (ih.trans g)

theorem survives (p : Nat) (e : Edit) (n : Nat) (h : atPop p e<4*tailAt p n)
    (m : 0<n) :
    queue p (patch e) (4*tailAt p n)=render (train n) := by
  rw [growth p _ rfl,retained,if_neg (by omega)]
  cases e
  · rfl
  simp only [atPop,firstPop,tailAt] at h
  rw [count,if_neg (by omega)]

end Rule30.CyclicScan.HornRepair
