import Rule30.DoubleRelayFramePairPayment

/-!
Any chosen positive X turn has a single editable selector. Both
of the resulting Y operations are genuine instructions, including
a successful decrement. The edited trajectory retains the entire
earlier clock history and reverses the eventual detector verdict.
-/
namespace Rule30.Two.Feedback.Five.Watch.Fold.Pair
open Fixed (Bits)
open Wire (At Tape site flow)

variable {m n u : Nat} {x : Row} {ds : Tape} {q b l r : Bool} {ps : List Task} {bs : Bits}

theorem select (t : Many .turn n ps) (i : Nat) (h : i<n) :
    ∃ p v, ps=p++(.turn::v) ∧ Many .turn i p ∧ Many .turn (n-i-1) v := by
  induction t generalizing i with
  | nil => omega
  | @idle n p a ih =>
    obtain ⟨g,d,e,w,z⟩ := ih i h
    exact ⟨.idle::g,d,by rw [e];rfl,.idle w,z⟩
  | @more n p a ih =>
    cases i with
    | zero => exact ⟨[],p,rfl,.nil,a⟩
    | succ i =>
      obtain ⟨g,d,e,w,z⟩ := ih i (by omega)
      exact ⟨.turn::g,d,by rw [e];rfl,.more w,by rw [Nat.succ_sub_succ_eq_sub];exact z⟩

theorem partition (p v : List Task) (bs : Bits) (b l : Bool) :
    rest (p++(.turn::v)) bs b l=tape p++(Task.turn.record++rest v bs b l) := by
  simp [rest,route,tape]

theorem reset (q : Bool) : flow [2,0,0,0] q=(!q) := by cases q <;> rfl

theorem history (e : bs=[] ∨ Frame.Peak bs) (t : Many .turn n ps)
    (h : At m x ds r) (v : At m (run x u) (Task.turn.record++rest ps bs b l) q) :
    Window.History x (u+89) (turnHead m (rest ps bs b l)-61)
      (!flow ds r) (Wire.time m ds.length) := by
  have a := openTurn v
  rw [←run_add] at a
  obtain ⟨d,f⟩ := synchronized h a
  rw [first,List.length_cons] at d
  have g := positions m (rest ps bs b l)
  apply Window.splice h.report (by unfold Wire.time;omega) g.2.2.2
  have c := (pay e t (received v)).continuation.result
  have p := (pay e t (altered v)).continuation.result
  have w : flow (pending (rest ps bs b l)) (!q)=(!flow (pending (rest ps bs b l)) q) := by
    rw [pending,joined,joined,reset,reset,c,p,opposite (!q)]
  have z := a.forcedReport
  rw [Wire.copy,w,Wire.changed,←first,←run_add,g.1,
    show turnHead m (rest ps bs b l)-54-7=turnHead m (rest ps bs b l)-61 by omega,
    show u+78+11=u+89 by omega] at z
  rw [show Wire.time m ds.length-(u+89)=
      2+13*(pending (rest ps bs b l)).length+Window.lag (Wire.horizon m) by unfold Wire.time;omega,
    ←f,first,Wire.flow,Wire.copy]
  exact z

theorem intervention (xs ys : Bits) (i : Nat) (w : i<value xs) :
    ∃ p v : List Task, bank .turn xs 1=p++(.turn::v) ∧
    let m := digits xs ys
    let bs := high ys
    let b := nextBit ys
    let l := bit ys
    let x := encoder.row (pack xs ys)
    let u := 143*p.length
    let s := Wire.site m m-99*↑p.length
    let a := value xs-i-1
    let q := low i
    let z := edit s (run x u)
    run x (u+89) (s-61)=q ∧ z (s-61)=(!q) ∧
    Payment m (run x (u+91)) q a v bs b l ∧ Payment m (run z 2) (!q) a v bs b l ∧
    Frame.Different (run x (u+143)) (run z 54) (s-99) ∧
    Window.History x (u+89) (s-61) (!answerBit xs ys) (time xs ys) := by
  have t := many .turn xs 1
  rw [Nat.mul_one] at t
  obtain ⟨p,v,g,a,d⟩ := select t i w
  have r : payload xs ys=tape p++(Task.turn.record++rest v (high ys) (nextBit ys) (bit ys)) := by
    change rest (bank .turn xs 1) (high ys) (nextBit ys) (bit ys)=_
    rw [g,partition]
  have j := ready xs ys
  have z := j
  rw [r] at z
  have h := walk z
  rw [(transfer a false 0).2] at h
  have c := toggleTurn (canonical ys) d h
  have e := history (canonical ys) d j h
  have v0 : flow (payload xs ys) false=answerBit xs ys := by
    rw [payload,outcome (canonical ys),fields];rfl
  have l : (payload xs ys).length=digits xs ys :=
    exactSize xs (high ys) (nextBit ys) (bit ys)
  rw [v0,l] at e
  have f : Wire.site (digits xs ys) (digits xs ys)-99*↑p.length=
      turnHead (digits xs ys) (rest v (high ys) (nextBit ys) (bit ys)) := by
    rw [r,List.length_append,(strand _ false).1] at l
    unfold turnHead Wire.site Window.center
    omega
  refine ⟨p,v,g,?_⟩
  dsimp only
  rw [row,f,run_add,run_add,run_add]
  exact ⟨c.1,c.2.1,c.2.2.1,c.2.2.2.1,c.2.2.2.2,e⟩

end Rule30.Two.Feedback.Five.Watch.Fold.Pair
