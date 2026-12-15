import Rule30.DoubleTapeThreeTandemStation
import Rule30.DoubleTapeThreeTandemEdit

/-!
A firing terminal comparison is sensitive to each bit of either
computed word, in every limb. Alter that bit alone and the stationary
detector stays silent for the whole modified trace.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Tandem.Bank
open Two.Feedback Recurrent
open Five.PairLatch (value exact_borrow)
set_option Elab.async false

variable {w : Bank} {r : Report.Flags} {x : Row} {q : State} {n i t : Nat}
  {u v : List Bool} {d : Bool}

private theorem passes (w : Bank) (q : State) (i : Nat) :
    w.C q (i+1)=(w.C q i &&
      decide (value (Five.Tandem.subtract (w.bits i) (w.B q i))=0)) := by
  rw [C,lower,Five.Tandem.subtract_append,Five.Tandem.terminal_append,
    exact_borrow (Five.Tandem.subtract (w.bits i) _)]
  rfl

theorem enabled (h : w.C q (n+1)=true) (le : i≤n) :
    value (w.bits i)=((w.block i).first (w.state q i)).toNat ∧
    (w.block i).second (w.state q i)=true := by
  have down (k j : Nat) (a : w.C q k=true) (b : j≤k) : w.C q j=true := by
    induction k with
    | zero => rwa [show j=0 by omega]
    | succ k ih =>
      by_cases eq : j=k+1
      · rwa [eq]
      rw [passes,Bool.and_eq_true] at a
      exact ih a.1 (by omega)
  have c := down (n+1) (i+1) h (by omega)
  rw [passes,Bool.and_eq_true,decide_eq_true_eq] at c
  rw [(w.entry q i).1,(w.entry q i).2]
  exact ⟨(Five.Tandem.zero_first _ _ (w.width i).1).mp c.2,c.1⟩

private theorem off (w : Bank) (i : Nat) : (w.script (i+1)).next 2=2 := by
  rw [script,loop_next,next,left,right,exact_borrow,exact_borrow]
  rfl

theorem quiet (h : Report.Site 6 w.script r (i+1) x 2) (t : Nat) :
    ¬alarm.fires (run x t) := by
  have enough (k : Nat) (le : t<14646*k) : ¬alarm.fires (run x t) := by
    induction k generalizing x i t with
    | zero => omega
    | succ k ih =>
      have e : Report.period 6 w.script (i+1)=14646 := by
        rw [Report.period,w.cost];rfl
      by_cases lo : t<14646
      · rw [←e] at lo
        intro b
        exact (by decide : (2:State)≠0) ((h.exact w.fits lo).mp b).2.2
      have s := h.step.2
      rw [e,w.off] at s
      have z := ih s (t:=t-14646) (by omega)
      rwa [←Rule30.run_add,show 14646+(t-14646)=t by omega] at z
  exact enough (t+1) (by omega)

private theorem approach (h : Report.Site 6 w.script r (i+1) (run x t) 2) (b : t≤7676)
    (j : Nat) : ¬alarm.fires (run x j) := by
  by_cases lt : j<t
  · intro a
    rw [alarm,Safe.hit] at a
    have e := Report.gap a (t:=t-j) (by
      rw [←Rule30.run_add,show j+(t-j)=t by omega]
      exact h.here.first) (by omega)
    omega
  have z := quiet h (j-t)
  rwa [←Rule30.run_add,show t+(j-t)=j by omega] at z

def instant (i j : Nat) (first : Bool) := 14646*i+8888+date j first
def changed (x : Row) (i j : Nat) (first : Bool) := change (row x i) j first
def challenge (x : Row) (i j : Nat) (first : Bool) (t : Nat) :=
  if t<instant i j first then run x t else run (changed x i j first) (t-instant i j first)

theorem one_cell (x : Row) (i j : Nat) (first : Bool) (a : Int) :
    changed x i j first a≠run x (instant i j first) a ↔ a=site j first := by
  rw [changed,instant,Rule30.run_add]
  exact one _ _ _ _

theorem suppress (h : alarm.fires (run (w.input (mark (n+1)) q) (14646*(n+1))))
    (le : i≤n) (e : w.bits i=u++(d::v)) (first : Bool) :
    let x := w.input (mark (n+1)) q
    let j := u.length
    run (row x i) (tick j+3) (origin j+2)=false ∧
    run (row x i) (tick j+4) (origin j+3)=true ∧
    run (changed x i j first) first.toNat (origin j+3)=false ∧
    ∀ t, ¬alarm.fires (challenge x i j first t) := by
  have active := ((w.once q n _).mp h).2
  have c : w.C q (n+1)=true := by
    rw [(w.flags q n).2,initialC,decide_eq_true active.1,decide_eq_true active.2]
    rfl
  have a := enabled c le
  let x := w.input (mark (n+1)) q
  have z : Report.Site 6 w.script (mark (n+1)) 0 x q := Report.start _ _ _ _
  have t := (z.execute i).leave
  rw [w.clock,show Report.wait 6=8888 by rfl,←Rule30.run_add] at t
  have p := t.prepared
  rw [Report.payload] at p
  have g := (w.block i).single p t.2 (u:=u) (d:=d) (v:=v) e a.1 a.2 first
  dsimp only at g
  have ready : Report.Site 6 w.script (mark (n+1)) (i+1)
      ((w.block i).edited (row x i) u.length first) 2 := by
    rw [Report.Site,Nat.mul_succ,show Report.slots 6*i+Report.slots 6=
      Report.slots 6*i+(3*6+4)+1 by unfold Report.slots;omega]
    exact g.2.2.2
  rw [edited,show (w.block i).op.period=5758 from w.cost _] at ready
  refine ⟨g.1,g.2.1,g.2.2.1,?_⟩
  intro s
  rw [challenge]
  split
  · rename_i lt
    intro hit
    have k := ((w.once q n _).mp hit).1
    have b := (w.width i).2
    rw [e,List.length_append,List.length_cons] at b
    unfold instant date tick at lt
    have low : (if first then 3 else 4)≤4 := by cases first <;> decide
    omega
  exact approach ready (by omega) _

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Tandem.Bank
