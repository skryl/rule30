import Rule30.CompassBellApertureSevenSoundPortRivetLoopFront

/-! A pulse independent of the output. The eastern 101 marks
the second pulse. A western 00 together with an eastern 010
marks the first. An approaching request leaves both markers
intact, even at the first lost high. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
open Watched.Control.Seven.Edge Packet
namespace Loop

def flag (a b u v w : Bool) :=
  (u && !v && w) || (!a && !b && !u && v && !w)
def marker (x : Row) := flag (x (-2)) (x (-1)) (x 1) (x 2) (x 3)
def sound (x : Row) := marker x && x 0
def miss (x : Row) := marker x && !x 0
def Same (x y : Row) (b : Int) := ∀i>b,x i=y i

variable {x y : Row} {b : Int} {j t : Nat}

theorem Same.after (a : Same x y b) (u : Nat) : Same (run x u) (run y u) (b+↑u) := by
  induction u with
  | zero => simpa [run] using a
  | succ u ih =>
    intro i l
    rw [run,run,Rule30.step,Rule30.step,ih _ (by omega),ih _ (by omega),ih _ (by omega)]

private theorem markers : ∀r : Fin 26,∀z∈levels true r.val,
    let f := fun a b=>flag a b (z.testBit 0) (z.testBit 1) (z.testBit 2)
    f ((track 2).1.testBit r.val) ((track 1).1.testBit r.val)=decide (r.val%13=12) ∧
    (23≤r.val → ∀a b,f a b=decide (r.val%13=12)) := by decide +kernel

theorem pulses (s : Stage y high) (a : Same x y (pin j)) (l : t≤date j) :
    marker (run x t)=decide (t%13=12) := by
  let n := t/26
  let r := t%26
  have lt : r<26 := by unfold r;omega
  have e : t=26*n+r := by unfold n r;omega
  have d : Stage (run y (26*n)) high := stageAt s (living n)
  obtain ⟨z,g,v⟩ := (around d lt).2
  rw [←run_add,←e] at v
  have w := a.after t
  unfold pin at w
  rw [marker,w 1 (by omega),w 2 (by omega),w 3 (by omega),
    show run y t 1=z.testBit 0 from (v 0 (by decide)).symm,
    show run y t 2=z.testBit 1 from (v 1 (by decide)).symm,
    show run y t 3=z.testBit 2 from (v 2 (by decide)).symm,show t%13=r%13 by omega]
  have m := markers ⟨r,lt⟩ z g
  by_cases k : t+2<date j
  · have u (i : Nat) : run y t (-↑i)=(track i).1.testBit r :=
      by rw [e,rimAt s _ lt]
    rw [w _ (by omega),w _ (by omega),show run y t (-2)=_ from u 2,
      show run y t (-1)=_ from u 1]
    exact m.1
  exact m.2 (by unfold date at l k;dsimp;omega) _ _

theorem priorPulse (s : Stage y high) (a : Same x y (pin j)) (l : t<date j) :
    sound (run x t)=decide (t%13=12) ∧ miss (run x t)=false ∧ ¬alarm.fires (run x t) := by
  have e := a.after t
  unfold pin at e
  have f := forever s (fun _=>rfl) t
  rw [sound,miss,pulses s a (by omega),e _ (by omega),←f.1,alarm_iff,e 0 (by omega),
    e 1 (by omega),e 2 (by omega),←alarm_iff]
  exact ⟨f.2.1.trans f.1.symm,f.intact,noAlarm s t⟩

theorem delivery (s : Stage y high) (a : Rightmost x y (pin j)) :
    (∀t≤date j,marker (run x t)=decide (t%13=12)) ∧
    (∀t<date j,sound (run x t)=decide (t%13=12) ∧ miss (run x t)=false ∧
      ¬alarm.fires (run x t)) ∧
    sound (run x (date j))=false ∧ miss (run x (date j))=true ∧
    alarm.fires (run x (date j)) := by
  have h := breakAt s a
  refine ⟨fun _ l=>pulses s a.2 l,fun _ l=>priorPulse s a.2 l,?_,?_,h.hit⟩
  · simp [sound,h.low]
  rw [miss,h.low,pulses s a.2 (Nat.le_refl _),decide_eq_true h.due]
  rfl

end Loop

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
