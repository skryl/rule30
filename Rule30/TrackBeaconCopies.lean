import Rule30.TrackBeaconNoGate
import Rule30.TrackBeaconSingleton

/-! One late restart fakes the three calibrated singleton signals
and the whole five-visit train. Even the first band test accepts
the wrong initial program data at this reset. -/
namespace Rule30.TrackBeacon
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track
open Ruler (frame)
set_option Elab.async false

variable {x y : Row} {q : Clock} {k K : Nat} {P w : Word}

theorem Stage.rank (a : Stage) : 7+a.index≤a.lead := by cases a <;> decide

theorem Stage.copy (a : Stage) (d : k+a.lead=K) (h : ∀j≥floor q K,x j=y j) :
    a.fire q x k=a.fire q y k := by
  have s : k≤K := by omega
  have p : floor q K≤pin q k (7+a.index) :=
    Int.le_of_lt (q.decreasing (by have := a.rank;omega :
      3*(k+(7+a.index))+1<3*K+15))
  rw [fire,fire,h _ (pin_ge s a.small.1),h _ (wire_ge s),h _ p]

theorem clone (e : Echo x (board q P w)) (a : Approaches P w) (b : 0<P.length)
    (s : w≠[]) (z : Last P w K) (T : Nat) :
    ∃D,T<D ∧ Train q (frame x D) K ∧ ∀r : Stage,r.Notice q (frame x D) := by
  obtain ⟨D,d,f,g⟩ := transcript e K T
  refine ⟨D,d,retold (train q s z) f g,?_⟩
  intro r
  obtain ⟨k,u⟩ := r.found b (a ⟨K,z.2⟩)
  have c := (r.endTime a b k).mp u
  have l : k+r.lead=K := by
    have v := (c K).mp z.2
    by_cases h : k+r.lead<K
    · exact False.elim (z.1 _ h ((c _).mpr (Nat.le_refl _)))
    omega
  obtain ⟨t,n,v⟩ := reaches (q:=q) ((before z (k:=k)).mpr (by omega))
  refine ⟨k,t,P,n,f _ _ _ _ v (by omega),?_⟩
  rw [r.copy l (g t)]
  exact (r.exactAt a b v).mpr c

theorem fake (s : Two.Config (Fin 1)) :
    (∀r : Stage,¬r.Notice clock (install loop s)) ∧
    (∀T,∃D K,T<D ∧ Train clock (frame (install loop s) D) K ∧
      ∀r : Stage,r.Notice clock (frame (install loop s) D)) := by
  refine ⟨fun r g => never s ((r.fixed loop s).mp g),?_⟩
  intro T
  let p := Universal.program
  let u := Universal.initial halt s
  have h := (Twin.Fixed.correct halt s).mpr (stopsNow s)
  obtain ⟨K,z⟩ := (stops (Twin.payload p) (Twin.word p u)).mp h
  have e : Echo (install loop s) (install halt s) := sameOrbit clock _ _
  obtain ⟨D,d,g,r⟩ := clone e (Twin.approaches p u)
    (List.length_pos_iff.mpr Twin.Fixed.nonempty) (twinWord p u) z T
  exact ⟨D,K,d,g,r⟩

end Rule30.TrackBeacon
