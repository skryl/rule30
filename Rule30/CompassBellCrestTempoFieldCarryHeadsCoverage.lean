import Rule30.CompassBellCrestTempoFieldCarryHeadsEncoding

/-! Every occupied command of the generated pair tape through the
terminal probe is in a physically read pair. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Heads
open Pulse (Word)
open Phase (parity)

theorem fromTape (p : Nat) (w : Word) (i : Nat) (h : i<w.length) :
    (go (cfg p w) i).tape.head?=w[i]? := by
  induction i generalizing p w with
  | zero => cases w <;> rfl
  | succ i ih =>
    cases w with
    | nil => simp at h
    | cons b w =>
      rw [List.length_cons] at h
      rw [go,iterateSource,pop,←go,ih _ _ (by rw [List.length_append];omega),
        List.getElem?_append_left (by omega),List.getElem?_cons_succ]

theorem blockHead (a b : Bool) (i : Nat) (h : (block a b)[i]?=some true) :
    i=0 ∨ i=1 := by
  by_cases g : i<2
  · omega
  rw [block,List.getElem?_append_right (by simpa using Nat.le_of_not_lt g),z] at h
  by_cases l : i-[a,b].length<(if b then 14 else 30)
  · rw [List.getElem?_eq_getElem (by rw [List.length_replicate];exact l),List.getElem_replicate] at h
    contradiction
  rw [List.getElem?_eq_none (by rw [List.length_replicate];omega)] at h
  contradiction

theorem among (a : Bool) (w : Word) (i : Nat) (h : (blocks a w)[i]?=some true) :
    ∃u b v,w=u++b::v ∧ (i=(u.flatMap piece).length ∨ i=(u.flatMap piece).length+1) := by
  induction w generalizing a i with
  | nil => simp [blocks] at h
  | cons b w ih =>
    rw [blocks] at h
    by_cases l : i<(block a b).length
    · rw [List.getElem?_append_left l] at h
      exact ⟨[],b,w,rfl,blockHead a b i h⟩
    rw [List.getElem?_append_right (by omega)] at h
    obtain ⟨u,c,v,rfl,k⟩ := ih _ _ h
    refine ⟨b::u,c,v,rfl,?_⟩
    rw [List.flatMap_cons,List.length_append,←blockSize a]
    omega

theorem every (w : Word) (i : Nat) (l : begin w≤i) (r : i≤probe w)
    (h : (go (start w) i).tape.head?=some true) :
    ∃u k,(i=k ∨ i=k+1) ∧ reads w k (spot w u) := by
  unfold probe command at r
  have z : i-begin w<(generated w).length := by
    rw [generated,List.length_append,blocksSize,
      show (trailer (parity w)).length=64 by cases parity w <;> decide]
    omega
  rw [show i=begin w+(i-begin w) by omega,plus,(written w).1,fromTape _ _ _ z,
    generated] at h
  by_cases k : i-begin w<(blocks false w).length
  · rw [List.getElem?_append_left k] at h
    obtain ⟨u,b,v,g,t⟩ := among false w _ h
    subst w
    exact ⟨u,_,by unfold command;omega,dataRead u v b⟩
  rw [List.getElem?_append_right (by omega),blocksSize] at h
  rw [blocksSize] at k
  refine ⟨w,command w w+3,?_,lastRead w⟩
  have g : 3≤i-begin w-(w.flatMap piece).length := by
    generalize i-begin w-(w.flatMap piece).length=j at h ⊢
    match j with
    | 0 | 1 | 2 => cases h
    | j+3 => omega
  unfold command
  omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Heads
