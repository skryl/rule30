import Rule30.DoubleRelayBobbinTrackHeddleForkSignal
import Rule30.DoubleRelayBobbinTrackHeddleForkFilm

/-! On a live 01 command, the old data remain in place. Each of the
two high pins can be lowered independently. Lowering the first alone
suppresses all later tests. Lowering the second always launches now. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Heddle.Fork
open Center.Reverse (word short)
open Ripple (Guard Launch visit fired First)
open Packet
set_option Elab.async false
set_option maxHeartbeats 950000
set_option maxRecDepth 5000

variable {v : Data} {j : Fin 3}

def routed (east : Row) (v : Data) (j : Fin 3) (a b : Bool) :=
  steer (enter east v j) a b

def column (east : Row) (v : Data) (j : Fin 3) (a b : Bool) :=
  track (board east v) (turn j-1) a b

def result (v : Data) (j : Fin 3) (a b : Bool) :=
  if b then (if a then answer v else none) else some j

theorem high (east : Row) (g : Live v j) (d : go (v j)=true) :
    left (enter east v j)=true ∧ right (enter east v j)=true := by
  obtain ⟨a,b⟩ := controls east g
  have p : v j=(false,true) := by
    cases e : v j with
    | mk u w =>
      rw [e] at d
      cases u <;> cases w <;> first | rfl | contradiction
  rw [p] at a b
  exact ⟨a,b⟩

theorem interventions (east : Row) (g : Live v j) (d : go (v j)=true) :
    let y := enter east v j
    routed east v j true true=run y 11 ∧
    routed east v j false true=run (Settle.put (run y 8) 31 false) 3 ∧
    routed east v j true false=run (Settle.put (run y 9) 22 false) 2 := by
  obtain ⟨l,r⟩ := high east g d
  have a := natural (enter east v j)
  have b := singleLeft (enter east v j) false
  have c := singleRight (enter east v j) false
  rw [l,r] at a;rw [r] at b;rw [l] at c
  exact ⟨a,b,c⟩

theorem stop (east : Row) (g : Live v j) (d : go (v j)=true) :
    let z := routed east v j false true
    Guard z ∧ Hold.Safe (visit z 13) false := by
  obtain ⟨h,p⟩ := loaded east v j
  obtain ⟨a,b⟩ := ((ports g).2.2.2 d).1
  have r := ready h false true
  have f := changed h p false true
  refine ⟨Ripple.guarded r (q:=branch (operand v j) false true)
    (fun i l => f i (by omega)) a,?_⟩
  exact fixed (r.returning 13) (Settle.throughRounds r f 13 34 (by decide)) b

theorem send (east : Row) (g : Live v j) (d : go (v j)=true) (a : Bool) :
    let z := routed east v j a false
    Guard z ∧ run z 2 17=true ∧ run z 8 17=true ∧ fired z=true := by
  obtain ⟨h,p⟩ := loaded east v j
  exact interpret (ready h a false) (changed h p a false) (((ports g).2.2.2 d).2 a)

theorem untouched (east : Row) (g : Live v j) (d : go (v j)=true) :
    column east v j true true=sample (board east v) := by
  have w := (interventions east g d).1
  have l := bounds j
  rw [observeAt] at w
  funext t
  by_cases a : t<11*((turn j-1)+1)
  · exact beforeTurn _ _ _ _ _ a
  let i := t-11*((turn j-1)+1)
  rw [column,show t=11*((turn j-1)+1)+i by dsimp [i];omega,afterTurn]
  change sample (routed east v j true true) i=_
  rw [w,sample,visit,←run_add,show turn j-1+1=turn j by omega]
  rfl

private theorem retained (east : Row) (g : Live v j) (a b : Bool)
    (u : Guard (routed east v j a b)) (t : Nat) :
    Hold.hit (column east v j a b) t ↔ 11*turn j≤t ∧
      Hold.hit (sample (routed east v j a b)) (t-11*turn j) := by
  have l := bounds j
  have e : turn j-1+1=turn j := by omega
  have r : Guard (visit (board east v) (turn j-1+1)) := by
    rw [e]
    exact (signal east g).1
  have p := history (initial east v) r (a:=a) (b:=b) u t
  rw [e] at p
  exact p

/-- All four settings, including the two single-cell interventions.
The right pin takes priority if both pins are lowered. -/
theorem steerable (east : Row) (g : Live v j) (d : go (v j)=true) (a b : Bool) (t : Nat) :
    Hold.hit (column east v j a b) t ↔
      ∃k,result v j a b=some k ∧ 11*(turn k+3)≤t ∧ t%11=0 := by
  cases b
  · obtain ⟨h,_,_,f⟩ := send east g d a
    have q : First (routed east v j a false) 0 := ⟨fun _ l => by omega,f⟩
    rw [retained east g _ _ h,h.alarm q]
    simp [result]
    omega
  cases a
  · obtain ⟨h,p⟩ := stop east g d
    rw [retained east g _ _ h]
    refine iff_of_false (fun u => (h.permanent (locked h p) _).2 u.2) ?_
    simp [result]
  rw [untouched east g d]
  exact alarm east v t

end Rule30.DoubleRelay.Bobbin.Track.Heddle.Fork
