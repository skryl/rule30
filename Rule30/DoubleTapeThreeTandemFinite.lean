import Rule30.DoubleTapeThreeTandemSuppress
import Rule30.DoubleTapeThreeReportRun

/-!
Finite dual-debit arithmetic on a common period-101 west exterior
and a blank east exterior. The reporting bit is unique in the
entire orbit, including after the finite tape has been consumed.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Tandem.Bank
open Two.Feedback
open Five.PairLatch (value)
open Report.End (Tail)
set_option Elab.async false

def finite (w : Bank) (q : State) (n : Nat) :=
  Report.End.row 6 w.script (mark n) q n

def encoder (f : List Bool → Bank) (q : List Bool → State) (n : List Bool → Nat) :=
  Report.End.encoder (fun u => Report.wrap 6 (f u).script (mark (n u))) q
    (fun u => Report.End.length 6 (n u))

theorem physical (f : List Bool → Bank) (q : List Bool → State) (n : List Bool → Nat)
    (u : List Bool) : (encoder f q n).row u=(f u).finite (q u) (n u) :=
  Report.End.physical _ _ _ _

variable {w : Bank} {x : Row} {q : State} {n i t : Nat} {u v : List Bool} {d : Bool}

theorem size (w : Bank) (n : Nat) :
    Report.End.date 6 w.script n=14646*n+8080 := by
  rw [Report.End.date,w.clock]

theorem finite_pin (w : Bank) (n : Nat) (a : Int) :
    w.finite 0 n a≠w.finite 2 n a ↔ a= -2 := by
  simp only [finite,Report.End.row,Report.End.mount,Three.select]
  by_cases e : a= -2
  · subst a
    simp
  by_cases lo : a< -2
  · simp [lo,e]
  rw [if_neg lo,if_neg lo,if_neg e,if_neg e]
  have j : decide ((0:State)≠1)=decide ((2:State)≠1) := rfl
  have k : decide ((0:State)=1)=decide ((2:State)=1) := rfl
  rw [j,k]
  simp [e]

theorem finite_once (w : Bank) (q : State) (n t : Nat) :
    alarm.fires (run (w.finite q (n+1)) t) ↔
      t=14646*(n+1) ∧ q≠1 ∧ value (w.lower (n+1))=(initialB q).toNat := by
  have h := Report.End.exact_time (r:=mark (n+1)) w.fits
    (n:=n+1) (by simp [mark]) q t
  rw [←w.hit q n]
  refine h.trans ?_
  constructor
  · rintro ⟨i,_,a,b,c⟩
    rw [mark,decide_eq_true_eq] at b
    subst i
    exact ⟨a.trans (w.clock _),c⟩
  rintro ⟨a,b⟩
  exact ⟨n+1,Nat.le_refl _,a.trans (w.clock _).symm,by simp [mark],b⟩

theorem finite_loaded (w : Bank) (q : State) (lt : i<n) :
    let x := row (w.finite q n) i
    let y := Report.End.target 6 w.script (mark n) n (i+1)
    Down x ((w.block i).loop.make y) ∧ Mode x (w.state q i) := by
  have a := Report.End.payload 6 w.script (mark n) q lt
  dsimp only at a
  rw [w.clock,show Report.wait 6=8888 by rfl] at a
  exact a

theorem finite_trace (w : Bank) (q : State) (i : Nat) (lt : i<n) :
    (w.block i).Trace (row (w.finite q n) i) (w.state q i) :=
  (Tandem.send (w.finite_loaded q lt).1 (w.finite_loaded q lt).2).1

theorem finite_words (w : Bank) (q : State) (n : Nat) :
    let x := w.finite q n
    w.operand x n=w.lower n ∧
    w.middle x n=Five.Tandem.subtract (w.lower n) (initialB q) ∧
    w.output x n=Five.Tandem.subtract (w.middle x n) (initialC q) :=
  sampled n (w.finite_trace q)

theorem finite_equations (w : Bank) (q : State) (n : Nat) :
    let x := w.finite q n
    value (w.middle x n)+(initialB q).toNat=
      value (w.operand x n)+2^(w.lower n).length*(w.B q n).toNat ∧
    value (w.output x n)+(initialC q).toNat=
      value (w.middle x n)+2^(w.lower n).length*(w.C q n).toNat :=
  measured n (w.finite_trace q)

private theorem silent (h : Tail 6 w.script (mark n) n (i+1) (run x t) 2)
    (le : i+1≤n) (b : t≤7676) (j : Nat) : ¬alarm.fires (run x j) := by
  by_cases lt : j<t
  · intro a
    rw [alarm,Safe.hit] at a
    obtain ⟨y,k,f⟩ := h.complete le
    have d : Drive (run x t) 1 := by
      have l := Report.End.mono 6 w.script le
      intro u lo hi
      rw [←f u (by unfold Report.End.date;omega)]
      exact k.here.first u lo hi
    have e := Report.gap a (t:=t-j) (by
      rw [←Rule30.run_add,show j+(t-j)=t by omega]
      exact d) (by omega)
    omega
  have z := h.quiet le (by simp [mark]) (fun _ a => quiet a) (j-t)
  rwa [←Rule30.run_add,show t+(j-t)=j by omega] at z

theorem finite_suppress (h : alarm.fires (run (w.finite q (n+1)) (14646*(n+1))))
    (le : i≤n) (e : w.bits i=u++(d::v)) (first : Bool) :
    let x := w.finite q (n+1)
    let j := u.length
    run (row x i) (tick j+3) (origin j+2)=false ∧
    run (row x i) (tick j+4) (origin j+3)=true ∧
    run (changed x i j first) first.toNat (origin j+3)=false ∧
    ∀ t, ¬alarm.fires (challenge x i j first t) := by
  have active := ((w.finite_once q n _).mp h).2
  have c : w.C q (n+1)=true := by
    rw [(w.flags q n).2,initialC,decide_eq_true active.1,decide_eq_true active.2]
    rfl
  have a := enabled c le
  let x := w.finite q (n+1)
  obtain ⟨p,k⟩ := w.finite_loaded q (show i<n+1 by omega)
  have g := (w.block i).single p k (u:=u) (d:=d) (v:=v) e a.1 a.2 first
  dsimp only at g
  have ready : Tail 6 w.script (mark (n+1)) (n+1) (i+1)
      ((w.block i).edited (row x i) u.length first) 2 := g.2.2.2
  rw [edited,show (w.block i).op.period=5758 from w.cost _] at ready
  refine ⟨g.1,g.2.1,g.2.2.1,?_⟩
  intro s
  rw [challenge]
  split
  · rename_i lt
    intro hit
    have z := ((w.finite_once q n _).mp hit).1
    have b := (w.width i).2
    rw [e,List.length_append,List.length_cons] at b
    unfold instant date tick at lt
    have low : (if first then 3 else 4)≤4 := by cases first <;> decide
    omega
  exact silent ready (by omega) (by omega) _

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Tandem.Bank
