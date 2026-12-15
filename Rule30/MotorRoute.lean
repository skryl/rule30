import Rule30.MotorRouteOrbit

/-!
One stationary observer reads the selected data bit. It does not know
the address, inspect the register, count resets or wait for a deadline.
-/
namespace Rule30.Quick.Seven.Library.Steer.Motor.Loop.Route
open Signal (heard)

private theorem later {z : Row} {j : Int} {w n : Nat}
    (h : Ready z j w) (far : 19≤j) (l : live w n) :
    heard z ↔ heard (run z (11*n)) := by
  constructor
  · rintro ⟨t,hit⟩
    have bound := Signal.afterDecision h far l hit
    refine ⟨t-11*n,(Signal.delay _ _).mp ?_⟩
    rw [show 11*n+(t-11*n)=t by omega]
    exact hit
  rintro ⟨t,hit⟩
  exact ⟨11*n+t,(Signal.delay _ _).mpr hit⟩

theorem answer (a b x y e : Bool) (u : Nat) :
    heard (checkpoint a b x y e u) ↔ result a b x y e=true := by
  obtain ⟨live',bit,off⟩ := readout a b x y e u
  have h := prepared 27 (load (stored a b x y e u))
  have q := (h.passes (by decide) live').1
  rw [saved,start,later h (by decide) live',Signal.exactSignal q (by omega)]
  constructor
  · intro fires
    cases eq : result a b x y e with
    | false => exact False.elim (escape (off eq) fires)
    | true => rfl
  intro yes
  exact ⟨0,bit.trans yes⟩

/-- No edit, fixed physical station and an arbitrary suffix. -/
theorem autonomous (a b x y : Bool) (u : Nat) :
    heard (launch a b x y u) ↔ select a b x y=true := by
  have r := later (prepared 19 _) (by decide) (schedule (first a b x y u)).2
  have h := answer a b x y false u
  rw [ordinary] at h
  exact r.trans h

/-- Flipping only the NAND at tick 88 reverses the reset count and
prevents every alarm. The edit does not reliably select the other datum. -/
theorem suppressed (a b x y : Bool) (u : Nat) :
    ¬heard (flipAt true 150 (run (launch a b x y u) 88)) := by
  intro h
  exact Bool.false_ne_true ((answer a b x y true u).mp h)

/-- The first eight returns preserve the two independent operands. -/
theorem address (a b x y : Bool) (u : Nat) :
    let z := launch a b x y u
    run z 88 150=nand a b ∧ run z 176 128=(a && b) ∧
    run z 176 353=x ∧ run z 176 351=y ∧
    ((∃ v, run z 198=start 37 v) ↔ run z 176 128=true) := by
  have h := registers a b x y false u
  have q := gate a b x y false u
  simp only [ordinary,←run_add,Bool.xor_false] at h q
  exact ⟨write _ _ _ _ _,h.1,h.2.1,h.2.2,q⟩

/-- Exact decisions at physical coordinates, independently of the observer. -/
theorem turn (a b x y : Bool) (u : Nat) :
    let z := launch a b x y u
    if a && b then run z 396 81=y else run z 352 77=x := by
  have h := prepared 27 (load (stored a b x y false u))
  obtain ⟨l,r,_⟩ := readout a b x y false u
  have q := (h.passes (by decide) l).1.decision.trans r
  rw [←run_add,←start,←saved,ordinary,←run_add] at q
  cases a <;> cases b <;> exact q

private theorem splitState (x m n : Nat) : state x (m+n)=state (state x n) m := by
  induction n generalizing x with
  | zero => rw [Nat.add_zero];rfl
  | succ n ih =>
    rw [Nat.add_succ]
    exact ih (payload x)

theorem reset_count (a b x y : Bool) (u : Nat) :
    let v := input a b x y u
    let n := if a && b then 10 else 8
    runs v n ∧ enabled (state v n)=false := by
  have h := further a b x y false u
  let k := extra a b false
  have bound : (if a && b then 10 else 8)=k+4 := by
    cases a <;> cases b <;> rfl
  have eq : state (input a b x y u) 4=stored a b x y false u := by
    simp only [stored,change,Bool.false_eq_true,↓reduceIte]
  dsimp only
  rw [bound,splitState,eq]
  refine ⟨?_,h.2⟩
  intro i hi
  by_cases lt : i<4
  · exact first _ _ _ _ _ i lt
  rw [show i=i-4+4 by omega,splitState,eq]
  exact h.1 (i-4) (by change i-4<k;omega)

theorem intact (a b x y : Bool) (u : Nat) :
    let v := input a b x y u
    let n := if a && b then 10 else 8
    run (launch a b x y u) (22*n)=start (19+2*↑n) (state v n) ∧
    reverseSteps n (state v n)=v ∧
    ¬∃ w, run (launch a b x y u) (22*n+22)=start (19+2*↑n+2) w := by
  have r := reset_count a b x y u
  have live' := (orbit (j:=19) (by decide) r.1).1
  refine ⟨live',recovered _ _,?_⟩
  dsimp only [launch]
  rw [run_add,live',cycle_iff,r.2]
  decide

/-- Site zero, including its unedited history before the diagnostic change. -/
def diagnostic (a b x y : Bool) (u t : Nat) :=
  if t<88 then run (launch a b x y u) t 0
  else run (checkpoint a b x y true u) (t-88) 0

theorem no_match (a b x y : Bool) (u t : Nat) :
    let atSite := diagnostic a b x y u
    ¬(atSite t=true ∧ atSite (t+1)=false ∧ atSite (t+11)=false) := by
  have early (s : Nat) (le : s≤98) :
      diagnostic a b x y u s=run (launch a b x y u) s 0 := by
    rw [diagnostic]
    split
    · rfl
    rename_i ge
    have eq : run (launch a b x y u) s=run (run (launch a b x y u) 88) (s-88) := by
      rw [←run_add,show 88+(s-88)=s by omega]
    rw [eq]
    apply light_cone
    intro j _ hj
    rw [checkpoint,flipAt,decide_eq_false (show ¬j=150 by omega),Bool.and_false,Bool.xor_false]
  dsimp only
  intro h
  by_cases lt : t<88
  · rw [early t (by omega),early (t+1) (by omega),early (t+11) (by omega)] at h
    have ge := Signal.afterDecision (t:=t) (prepared 19 _) (by decide)
      (schedule (first a b x y u)).2 h
    omega
  have late (s : Nat) (ge : 88≤s) :
      diagnostic a b x y u s=run (checkpoint a b x y true u) (s-88) 0 :=
    if_neg (by omega)
  rw [late t (by omega),late (t+1) (by omega),late (t+11) (by omega),
    show t+1-88=t-88+1 by omega,show t+11-88=t-88+11 by omega] at h
  exact suppressed a b x y u ⟨t-88,h⟩

end Rule30.Quick.Seven.Library.Steer.Motor.Loop.Route
