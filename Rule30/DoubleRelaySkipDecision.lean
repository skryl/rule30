import Rule30.DoubleRelaySkipFork

/-!
Change the sign after any chosen positive X turn. The source
continuations have identical X and Y, with opposite live probe
labels. Their next zero tests choose whether to halve Y.
-/
namespace Rule30.Two.Feedback.Five.Watch.Fold.Skip
open Wire (At Tape site flow)
open Fixed (Bits)

def wait (ps : List Task) (ys : Bits) := 143*(ps++introY ys).length

structure Decision (m n : Nat) (ps : List Task) (ys : Bits) (x y : Row) (q : Bool) : Prop where
  left : Track m x (plan ps ys) q (test q n (value ys)) (answer ys (Layout.flip q n))
  right : Track m y (plan ps ys) (!q) (test (!q) n (value ys)) (answer ys (!Layout.flip q n))
  turns : Many .turn n ps
  canonical : ys=[] ∨ Frame.Peak ys
  split : Frame.Peak ys →
    Fork m ys (run x (wait ps ys)) (run y (wait ps ys)) (Layout.flip q n)

variable {m n i : Nat} {x y : Row} {q : Bool} {ps : List Task} {ys : Bits}

theorem launch (e : Frame.Peak ys) (a : Many .turn n ps)
    (v : At m x (tape (plan ps ys)) q) :
    At m (run x (wait ps ys)) (tape (route ys)) (Layout.flip q n) := by
  cases ys with
  | nil => exact False.elim (e.nonempty rfl)
  | cons b bs =>
    rw [plan,←List.append_assoc] at v
    exact shift v ((a.turn q _).join (prepare b bs _))

theorem decision (e : ys=[] ∨ Frame.Peak ys) (a : Many .turn n ps)
    (v : At m x (tape (plan ps ys)) q) (w : At m y (tape (plan ps ys)) (!q)) :
    Decision m n ps ys x y q := by
  have z := startTrack a e w
  rw [Wire.flipNot] at z
  refine ⟨startTrack a e v,z,a,e,?_⟩
  intro p
  have d := launch p a w
  rw [Wire.flipNot] at d
  exact fork p (launch p a v) d

theorem Decision.zero (d : Decision m n ps ys x y q) :
    let t := 143*ps.length
    let u := run x t
    let v := run y t
    let r := Layout.flip q n
    let s := site m (tape (introY ys++route ys)).length
    Live (test r 0 (value ys)) u ∧ Live (test (!r) 0 (value ys)) v ∧
    say u s=[(.probe r,some true,if r then .preA else .first)] ∧
    say v s=[(.probe (!r),some true,if r then .first else .preA)] := by
  have a := shift (ps:=ps) d.left.ready (d.turns.turn q (value ys))
  have b := shift (ps:=ps) d.right.ready (d.turns.turn (!q) (value ys))
  rw [Wire.flipNot] at b
  have e := d.canonical
  have h := startTrack Many.nil e a
  have g := startTrack Many.nil e b
  dsimp only
  refine ⟨h.coupled,g.coupled,?_⟩
  rw [introY,List.singleton_append,List.cons_append,consTape] at a b ⊢
  rw [(identify a).2,(identify b).2]
  cases Layout.flip q n <;> exact ⟨rfl,rfl⟩

theorem Decision.common (d : Decision m n ps ys x y q)
    (i : Nat) (l : i≤(plan ps ys).length) :
    let s := site m (tape (plan ps ys)).length-99*↑i
    let a := run x (143*i)
    let b := run y (143*i)
    (∀ j<s,a j=b j) ∧ read a s=read b s :=
  lowerAll _ d.left.ready d.right.ready i l

theorem splitTurn (t : Many .turn n ps) (i : Nat) (h : i<n) :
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

theorem changed (i n : Nat) :
    Layout.flip (!Pair.low i) n=Pair.low (i+n+1) := by
  rw [Pair.low,Pair.low,show i+n+1=i+1+n by omega,Wire.flipAdd,Clock.alternate]
  rw [←Wire.flipNot]

theorem intervention (xs ys : Bits) (i : Nat) (w : i<value xs) :
    ∃ p v : List Task, bank .turn xs 1=p++(.turn::v) ∧
    let m := digits xs ys
    let u := 143*p.length
    let s := site m m-99*↑p.length
    let x := encoder.row (Pair.pack xs ys)
    let r := !Pair.low i
    let z := edit (run x u) s
    run x (u+141) (s-97)=r ∧ z (s-97)=(!r) ∧
    Decision m (value xs-i-1) v (Frame.trim ys) (run x (u+143)) (run z 2) r ∧
    Frame.Different (run x (u+143)) (run z 2) (s-99) ∧
    Window.History x (u+141) (s-97)
      (answer (Frame.trim ys) (!Pair.low (value xs))) (time xs ys) := by
  obtain ⟨p,v,g,a,d⟩ := splitTurn (strip .turn xs) i w
  have r : payload xs ys=tape p++(Task.turn.record++tape (plan v (Frame.trim ys))) := by
    rw [payload,setup,plan,g,List.append_assoc,List.cons_append,tape,List.flatMap_append,
      List.flatMap_cons]
    rfl
  have j := ready xs ys
  have f := j
  rw [r] at f
  have h := walk f
  rw [(a.turn false 0).update] at h
  have z := fired h
  have e := history j h
  have k := decision (Frame.peak ys) d z.2.2.1 z.2.2.2.1
  have b := (strand _ _).2.trans k.right.stage.update
  rw [show Task.turn.act (Layout.flip false i)=(!Pair.low i) by rfl,changed,
    show i+(value xs-i-1)+1=value xs by omega] at b
  rw [show Task.turn.act (Layout.flip false i)=(!Pair.low i) by rfl,b,exactSize] at e
  have l := exactSize xs ys
  rw [r,List.length_append,(strand _ false).1] at l
  have t : site (digits xs ys) (digits xs ys)-99*↑p.length=
      site (digits xs ys) (Task.turn.record++tape (plan v (Frame.trim ys))).length := by
    unfold site Window.center
    omega
  refine ⟨p,v,g,?_⟩
  dsimp only
  rw [row,t,run_add,run_add]
  exact ⟨z.1,z.2.1,k,z.2.2.2.2,e⟩

end Rule30.Two.Feedback.Five.Watch.Fold.Skip
