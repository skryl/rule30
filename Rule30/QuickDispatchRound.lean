import Rule30.QuickDispatchLoop
import Rule30.QuickDispatchLayout

/-!
One selected instruction and its successor always take 24 ticks
together. The successor computes NAND of two copies of the first
result, so it gives the complement and uses the complementary interval.
The two possible paths meet the next clock on the same tick.
-/
namespace Rule30.Quick.Dispatch
open Return (Safe resume start)
open Pace (input firstBit secondBit gap)

def wait (b : Bool) := gap b-3

theorem total (b : Bool) : wait b + gap (!b)=21 := by cases b <;> decide

structure Echo (u : Row) (b : Bool) : Prop where
  loaded : Pace.Starts u b
  left : run u (wait b) 3=b
  right : run u (wait b) 4=b
  second : Pace.Computes (run u (wait b))
  out1 : run u (wait b+7) 1=(!b)
  out2 : run u (wait b+7) 2=(!b)
  exact : ∀ t, t≤21 → (Pace.clocked.fires (run u t) ↔ t=wait b ∨ t=21)
  next : ∃ z, Pace.Active z ∧ run u 21=input z

variable {x : Nat} {p q b : Bool}

private theorem cycle (r : Safe x) (e : enable (resume x)=b) :
    run (start x) (wait b)=input (Pace.enter (resume x)) := by
  rw [Pace.enter,e]
  cases b
  · rw [show wait false=4+(8+1) by rfl,run_add,r.entry.1,run_add,r.2.pass]
    rfl
  rw [show wait true=4+1 by rfl,run_add,r.entry.1];rfl

theorem echo (r : Safe x) (e : enable (resume x)=b)
    (l : firstBit (Pace.enter (resume x))=b)
    (m : secondBit (Pace.enter (resume x))=b) : Echo (start x) b := by
  let y := Pace.enter (resume x)
  have a : Pace.Active y := Pace.enters r.2
  have g : run (start x) (wait b)=input y := cycle r e
  have v : Pace.result y=(!b) := by rw [Pace.result,l,m,nand,Bool.and_self]
  have w : Pace.answer (input y)=(!b) := (Pace.read a).2.2.trans v
  have h := Pace.computes a
  have s := Pace.fromCapture r e
  refine ⟨s,?_,?_,by rw [g];exact h,?_,?_,?_,Pace.advance y,(Pace.reset a).1,?_⟩
  · rw [g,input,a.1.partial 1 (by decide)]
    exact l
  · rw [g,input,a.1.partial 1 (by decide)]
    exact m
  · rw [run_add,g]
    exact h.2.2.2.1.trans w
  · rw [run_add,g]
    exact h.2.2.2.2.1.trans w
  · intro t ht
    by_cases z : t≤wait b
    · rw [s.2.2.1 t z]
      have k : wait b<21 := by cases b <;> decide
      change (t=wait b ↔ _)
      omega
    have k := total b
    have eq : run (start x) t=run (input y) (t-wait b) := by
      rw [←g,←run_add,Nat.add_sub_of_le (by omega)]
    rw [eq,Pace.exact a _ (by rw [v];omega),v]
    omega
  rw [←total b,run_add,g,←v]
  exact (Pace.reset a).2

def Feedback (u : Row) (p q : Bool) :=
  Echo (run u 3) (nand p q) ∧ Pace.Computes u ∧
    (q=true → run u 3 2=nand p q ∧ ∀ v, Echo (put (run u 3) v) v)

theorem feedback (r : Ready x) (m : (label p q).fires (input x)) :
    Feedback (input x) p q := by
  have z : run (input x) 3=start (sweep (sweep x 1) 3) := by
    rw [input,←run_add,r.partial 4 (by decide)]
    rfl
  have h := facts (bits r m)
  have c := Pace.computes (issue r ((recognize r _ _).mp m).1)
  unfold Feedback
  rw [z]
  cases q
  · obtain ⟨_,s,e,l,k⟩ := h true
    refine ⟨?_,c,by simp⟩
    rw [show nand p false=result false true by cases p <;> rfl]
    exact echo s e l k
  have eq : start (sweep (sweep x 1) 3) 2=nand p true := by
    rw [nand,Bool.and_true]
    exact (h true).1 rfl
  have all (v : Bool) : Echo (put (start (sweep (sweep x 1) 3)) v) v := by
    obtain ⟨_,s,e,l,k⟩ := h v
    rw [start,capture_state]
    exact echo s e l k
  have same : ∀ u : Row, put u (u 2)=u := by
    intro u
    funext i
    rw [put]
    split
    · next t => rw [t]
    rfl
  refine ⟨?_,c,fun _ => ⟨eq,all⟩⟩
  have a := all (nand p true)
  rw [←eq,same,eq] at a
  exact a

theorem responds (r : Safe x) {t : Nat} (m : (label p q).fires (run (start x) t)) :
    Feedback (run (start x) t) p q := by
  obtain ⟨i,rfl,u⟩ := (timed r _ _ _).mp m
  have z : run (start x) (5+8*i)=input (word (resume x) i) := by
    rw [show 5+8*i=4+(8*i+1) by omega,run_add,r.entry.1,run_add,r.2.round];rfl
  rw [z]
  exact feedback (r.2.stable i) ((recognize (r.2.stable i) p q).mpr u)

theorem complete (g h : Fin 16) (a b : Bool) (u : Nat) :
    let z := initial g h a b u
    let p := Program.value g a b
    let q := Program.value h a b
    ∃ t, 5≤t ∧ t≤117 ∧ Choice z p q t ∧ Feedback (run z t) p q := by
  obtain ⟨t,l,k,c⟩ := (computer g h a b u).2.1
  have r := (valid (Agree.of_or _ u 125) (checked h g a b)).1
  exact ⟨t,l,k,c,responds r c.1⟩

theorem Feedback.again {u : Row} (h : Feedback u p q) :
    Pace.Computes (run u 24) ∧
    ∀ t, 0<t → t≤24 → (Pace.clocked.fires (run u t) ↔ t=gap (nand p q) ∨ t=24) := by
  obtain ⟨r,e,g⟩ := h.1.next
  constructor
  · rw [show 24=3+21 by rfl,run_add,g]
    exact Pace.computes e
  intro t lo ht
  by_cases l : t<3
  · have b := (Pace.positive (Pace.answer u)).1
    have c := (Pace.positive (nand p q)).1
    rw [h.2.1.2.2.2.2.2 t lo (by omega)]
    omega
  have a := h.1.exact (t-3) (by omega)
  rw [←run_add,Nat.add_sub_of_le (by omega),wait] at a
  have := (Pace.positive (nand p q)).1
  rw [a];omega

end Rule30.Quick.Dispatch
