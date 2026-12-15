import Rule30.DoubleRelaySlopeReturn

/-!
A single physical sign at frame tick 128 determines both the
next opcode and the rate of the whole following pass. Both live
configurations at the decision have identical X and zero Y.
-/
namespace Rule30.Two.Feedback.Five.Watch.Fold.Slope
open Wire (At Tape flow)
open Fixed (Bits)

def Trigger (m : Nat) (x : Row) (bs : Bits) (b q : Bool) :=
  At m (run x 117) (Frame.trigger b bs) q

def altered (m : Nat) (x : Row) (bs : Bits) := Frame.cut (Frame.head m bs) x

structure Switch (m : Nat) (x : Row) (bs : Bits) (r : Bool) : Prop where
  sign : run x 128 (Frame.head m bs-88)=r
  ordinary : run x 130 (Frame.head m bs-90)=r
  forced : run (altered m x bs) 2 (Frame.head m bs-90)=(!r)
  left : Live (choice (value bs) r) (run x 130)
  right : Live (choice (value bs) (!r)) (run (altered m x bs) 2)
  fork : Fork m bs (run x 143) (run (altered m x bs) 15) r

variable {m u : Nat} {x : Row} {ds : Tape} {bs : Bits} {b q r : Bool}

theorem clicked (e : Frame.Peak bs) (h : Trigger m x bs b q) :
    Switch m x bs (mix b q) := by
  unfold Trigger at h
  have v := Frame.position m b bs
  have s := h.wrote
  rw [Wire.sign,←Frame.trigger,v.2.1,←run_add,
    show Frame.head m bs-81-7=Frame.head m bs-88 by omega,Frame.command] at s
  have a := h.next
  have g := h.force
  rw [←run_add,Frame.command] at a
  rw [←Frame.trigger,←Frame.cutAt,Frame.command] at g
  have f := a.bit
  have p := g.bit
  rw [v.2.2.1] at f p
  have d := opposite e a.copy g.copy
  refine ⟨s,f,p,.picked a d.left.now.coupled,.picked g d.right.now.coupled,?_⟩
  rw [←run_add,←run_add] at d
  exact d

theorem Switch.program (h : Switch m x bs r) :
    let a := choice (value bs) r
    let d := choice (value bs) (!r)
    a.x=d.x ∧ a.y=0 ∧ d.y=0 ∧
    code a.pc≠code d.pc ∧ advance a=scan (value bs) 0 r ∧
    advance d=scan (value bs) 0 (!r) ∧
    max (receipts m (run x 143) bs) (receipts m (run (altered m x bs) 15) bs)=
      min (receipts m (run x 143) bs) (receipts m (run (altered m x bs) 15) bs)+value bs+1 := by
  refine ⟨rfl,rfl,rfl,?_,(select _ _).1,(select _ _).1,h.fork.distance⟩
  cases r <;> simp [choice,code,liftOp,Fold.table]

theorem column (e : Frame.Peak bs) (h : At m x ds r)
    (v : Trigger m (run x u) bs b q) :
    Window.History x (u+128) (Frame.head m bs-88) (!flow ds r) (Wire.time m ds.length) := by
  unfold Trigger at v
  rw [←run_add] at v
  obtain ⟨l,p⟩ := synchronized h v
  rw [Frame.trigger,List.length_cons] at l
  have z := (Frame.position m b bs).2.1
  apply Window.splice h.report (by unfold Wire.time;omega)
    (by unfold Frame.head Wire.site Window.center;have := Window.pinLarge (Wire.horizon m);omega)
  have f := v.forcedReport
  have d (k : Bool) : flow (Frame.opening bs) k=mix (tm (value bs)) k := by
    rw [Frame.opening,Wire.flow,Wire.copy,Frame.result (.inr e)]
  rw [Frame.command,d,complement] at f
  rw [show Wire.time m ds.length-(u+128)=
      2+13*(Frame.opening bs).length+Window.lag (Wire.horizon m) by unfold Wire.time;omega,
    ←p,Frame.trigger,Wire.flow,Frame.command,d]
  rw [Wire.changed,←run_add,←Frame.trigger,z,show Frame.head m bs-81-7=Frame.head m bs-88 by omega,
    show u+117+11=u+128 by omega] at f
  exact f

theorem intervention (xs ys : Bits) (e : Frame.Peak (Pair.high ys)) :
    let bs := Pair.high ys
    let t := Pair.age xs ys
    let m := Pair.digits xs ys
    let x := Pair.encoder.row (Pair.pack xs ys)
    let r := Pair.carried (value xs) (Pair.nextBit ys) (Pair.bit ys)
    Switch m (run x t) bs r ∧
    Window.History x (t+128) (Frame.head m bs-88) (!Pair.answerBit xs ys) (Pair.time xs ys) := by
  have v := Pair.highAt (Pair.readyBias xs ys)
  have h := Pair.ready xs ys
  rw [Pair.row] at v
  have a : Trigger (Pair.digits xs ys) (run (Pair.data xs ys) (Pair.age xs ys))
      (Pair.high ys) (Pair.nextBit ys) (mix (Pair.bit ys) (Pair.low (value xs))) := v
  have g := column e h a
  have d : (Pair.payload xs ys).length=Pair.digits xs ys :=
    Pair.exactSize xs (Pair.high ys) (Pair.nextBit ys) (Pair.bit ys)
  have z : flow (Pair.payload xs ys) false=Pair.answerBit xs ys := by
    rw [Pair.payload,Pair.outcome (.inr e),Pair.fields];rfl
  rw [d,z] at g
  dsimp only
  rw [Pair.row]
  exact ⟨clicked e a,g⟩

end Rule30.Two.Feedback.Five.Watch.Fold.Slope
