import Rule30.CopperGuardTwoStep

/-!
Simulation with the actual mounted Queue durations. Its initial
configurations are the programmed input family source w. Only this
decidable family is claimed, with one common future contact per width.
-/
namespace Rule30.Rotor.Front.Pair.Compass.CopperGuard.Two
open Pulse (Word)

def endIndex (w : Word) := count (payload w).length+2

theorem endBy (w : Word) (a : true∉w) : CTS.halted (current w (endIndex w)) := by
  have e : true∉payload w := fun p => a ((present w).mp p)
  rw [current,endIndex,source,Siren.add,generated,output,List.count_eq_zero_of_not_mem e,
    show twice (List.replicate 0 true++[false])=[false,false] from rfl,pair]
  rfl

theorem small (w : Word) : 2^(3*endIndex w)≤deadline (payload w).length := by
  apply Nat.le_trans _ (Nat.le_add_right ..)
  apply Nat.pow_le_pow_right (by decide)
  unfold endIndex head count
  omega

variable {w : Word} {i t : Nat}

theorem before (g : Visit w i t) (h : true∉w) : t≤date w.length := by
  have a := endBy w h
  have u : i≤endIndex w := Nat.le_of_not_lt (fun z => g.1 _ z a)
  suffices k : ∀ (d j s : Nat), j+d=endIndex w → Visit w j s → s≤date w.length from
    k (endIndex w-i) i t (by omega) g
  intro d
  induction d with
  | zero =>
    intro j s e v
    have b := v.2.2
    change (current w (endIndex w)).tape=[] at a
    rw [Nat.add_zero] at e
    rw [e,a,Queue.vacant] at b
    exact Nat.le_trans (by rw [←b];exact Nat.le_add_left ..)
      (Nat.le_trans (small w) (timing w))
  | succ d ih =>
    intro j s e v
    by_cases z : CTS.halted (current w j)
    · have b := v.2.2
      rw [show (current w j).tape=[] from z,Queue.vacant] at b
      have l : 2^(3*j)≤2^(3*endIndex w) := Nat.pow_le_pow_right (by decide) (by omega)
      exact Nat.le_trans (by rw [←b];exact Nat.le_add_left ..)
        (Nat.le_trans l (Nat.le_trans (small w) (timing w)))
    obtain ⟨k,_,_,x⟩ := step v z
    exact Nat.le_trans (Nat.le_add_right ..) (ih _ _ (by omega) x)

theorem early (g : Visit w i t) (h : true∉w) :
    Copper.raw prog t≤due (date w.length) :=
  Nat.le_trans (Nat.mul_le_mul_left _ (before g h)) (Nat.le_add_right ..)

def Rel (c : CTS.Config prog) (x : Row) :=
  ∃ w i t, Visit w i t ∧ c=current w i ∧ x=run (start w) (Copper.raw prog t)

def simulation : Simulation (@CTS.next prog) CTS.halted Watched.alarm where
  Rel := Rel
  finish := by
    rintro _ _ ⟨w,i,t,g,rfl,rfl⟩ h
    have z := (draining w).mp ⟨i,h⟩
    refine ⟨due (date w.length)-Copper.raw prog t,?_⟩
    rw [←run_add,Nat.add_sub_of_le (early g z)]
    exact (alert w z).1
  advance := by
    rintro _ _ ⟨w,i,t,g,rfl,rfl⟩ h
    obtain ⟨k,p,_,r⟩ := step g h
    have f : Copper.raw prog t+Copper.raw prog k=Copper.raw prog (t+k) :=
      (Nat.mul_add ..).symm
    refine ⟨Copper.raw prog k,Nat.mul_pos (by change 0<q.P;rw [period.1];decide) p,
      ⟨w,i+1,t+k,r,(successor w i).symm,by rw [←run_add,f]⟩,?_⟩
    intro j l a
    rw [←run_add] at a
    by_cases b : true∈w
    · exact quiet w b ⟨_,a⟩
    have e := early r b
    exact (alert w b).2 _ (by omega) a

theorem begins (w : Word) : simulation.Rel (source w) (encoding.row w) := by
  refine ⟨w,0,0,begin w,rfl,?_⟩
  rw [installed,Copper.raw,Nat.mul_zero]
  rfl

theorem correct (w : Word) :
    Halts CTS.next CTS.halted (source w) ↔ Watched.alarm.eventually (encoding.row w) :=
  simulation.correct (begins w)

end Rule30.Rotor.Front.Pair.Compass.CopperGuard.Two
