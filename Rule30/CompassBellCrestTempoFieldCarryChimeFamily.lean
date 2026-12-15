import Rule30.CompassBellCrestTempoFieldCarryChimeDiagnostic

/-! Equal length words give unboundedly many choices of first
date. Either single edit cancels the first report and every
following one, or creates them all on a silent input. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Chime
open Pulse (Word)
open Recur
open Recur.Tag (z data pad tail piece guide fill input stage first second begin block bias phase reg blocks)

open Recur.Tag (reports)

def family (n q : Nat) (b : Bool) := Tag.family n (2*q) b
def schedule (n q t : Nat) :=
  t=finish (n+1) ∨ ∃j,t=finish (n+2+2*q)+447663*j

theorem size (n q : Nat) (b : Bool) : (family n q b).length=n+2+2*q := by
  rw [family,Tag.size];omega

theorem earlyState (w : Word) (i : Nat) (h : i≤w.length) :
    current w i=Tag.current w i := by
  unfold current Tag.current
  induction i with
  | zero => rfl
  | succ i ih => rw [Recur.state,Recur.state,ih (by omega),earlyMenu w i (by omega)]

theorem inData (n q : Nat) (b : Bool) (i : Nat) (h : i<n+2+2*q) :
    menu (family n q b) i=(if i<n then true else if i=n+1 then b else false) := by
  rw [earlyMenu _ _ (by rw [size];omega),family,Tag.inputBit]

theorem high (n q : Nat) (b : Bool) :
    current (family n q b) (n+1)=true ∧ menu (family n q b) (n+1)=b := by
  rw [earlyState _ _ (by rw [size];omega),inData _ _ _ _ (by omega),
    if_neg (by omega),if_pos rfl]
  exact ⟨(Tag.switch _ _ _).1,rfl⟩

theorem zeros (n q : Nat) (b : Bool) (i : Nat) (l : i≤q) :
    current (family n q b) (n+2+2*i)=b := by
  induction i with
  | zero =>
    have p := high n q b
    change Recur.result (current (family n q b) (n+1)) (menu (family n q b) (n+1))=b
    rw [p.1,p.2]
    cases b <;> rfl
  | succ i ih =>
    have p := ih (by omega)
    unfold current at p ⊢
    rw [show n+2+2*(i+1)=n+2+2*i+1+1 by omega,Recur.state,Recur.state,p,
      inData _ _ _ _ (by omega),inData _ _ _ _ (by omega),
      if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)]
    cases b <;> rfl

theorem chosen (n q : Nat) (b : Bool) : root (family n q b)=b := by
  rw [root,size]
  exact zeros n q b q (by omega)

theorem beforeTail (n q : Nat) (b : Bool) (i : Nat) (h : i<n+2+2*q) :
    mark (seed (family n q b)) i=true ↔ b=true ∧ i=n+1 := by
  rw [sample,atOne,Bool.and_eq_true]
  by_cases u : i=n+1
  · rw [u,(high n q b).1,(high n q b).2]
    simp
  rw [inData _ _ _ _ h,if_neg u]
  by_cases d : i<n
  · rw [earlyState _ _ (by rw [size];omega) ,family,(Tag.initialRun n (2*q) b i (by omega)).1]
    simp [u]
  simp [u,d]

theorem events (n q : Nat) (b : Bool) (t : Nat) :
    reports (seed (family n q b)) t ↔ b=true ∧ schedule n q t := by
  by_cases p : finish (n+2+2*q)≤t
  · rw [suffix _ _ (by rw [size];exact p),chosen,size,schedule,or_iff_right
      (by unfold finish period at *;omega)]
  have v : ¬∃j,t=finish (n+2+2*q)+447663*j := by omega
  rw [schedule,or_iff_left v,completes]
  constructor
  · rintro ⟨i,rfl,u⟩
    obtain ⟨l,rfl⟩ := (beforeTail n q b i (by unfold finish period at *;omega)).mp u
    exact ⟨l,rfl⟩
  rintro ⟨l,rfl⟩
  exact ⟨n+1,rfl,(beforeTail _ _ _ _ (by omega)).mpr ⟨l,rfl⟩⟩

theorem interventions (n q : Nat) (b e f : Bool) (t : Nat) :
    observed (family n q b) (n+1) e f t ↔ Recur.flip b e f=true ∧ schedule n q t := by
  rcases Nat.lt_trichotomy t (finish (n+1)) with l|l|l
  · rw [ahead _ _ _ _ _ l,events]
    have h : ¬schedule n q t := by unfold schedule;unfold finish period at *;omega
    simp [h]
  · rw [l,rightNow,(high n q b).1,(high n q b).2]
    simp [schedule]
  by_cases p : finish (n+2+2*q)≤t
  · rw [editedTail _ _ _ _ _ l (by unfold finish period at *;omega)
      (by rw [size];exact p),chosen,size,schedule,or_iff_right (by omega)]
  have h : ¬schedule n q t := by unfold schedule;omega
  rw [afterEdit _ _ _ _ _ l,asPair]
  simp only [h,and_false,iff_false]
  rintro ⟨i,rfl,_,u⟩
  rw [inData _ _ _ _ (by unfold finish period at *;omega),
    if_neg (by unfold finish period at *;omega),if_neg (by unfold finish period at *;omega)] at u
  contradiction

theorem dates (m j : Nat) (l : j≤m) :
    let w := family (2*j) (m-j) true
    let v := family (2*j) (m-j) false
    w.length=2*m+2 ∧ v.length=2*m+2 ∧
    reports (seed w) (finish (2*j+1)) ∧
    (∀t<finish (2*j+1),¬reports (seed w) t) ∧ (∀t,¬reports (seed v) t) := by
  simp only [size,events,schedule]
  refine ⟨by omega,by omega,by simp,?_,by simp⟩
  unfold finish period
  omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Chime
