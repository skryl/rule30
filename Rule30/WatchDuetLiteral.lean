import Rule30.WatchDuetFlip

/-!
Only two cells vary with the input bits, even in the stationary
construction. Five crossings put them into the reusable pair of
registers. Every intermediate transition can be read in the run.
-/
namespace Rule30.Watched.Control.Motion.Duet

open Store FeedRail
open Twelve.Guard (deadline)

def literal (i : State) (z : Nat) :=
  0x995+2*(first i).toNat+2^24*(second i).toNat+2^132*z

def init := stage 0 0 0 0 5
def prepare (fs : List Map) := init++text fs

theorem init_size : width init=60 ∧ time init=150 := by decide +kernel

theorem operands (i : State) (z : Nat) :
    (literal i z).testBit 1=first i ∧ (literal i z).testBit 24=second i := by
  have a : ∀ j : State,(literal j 0).testBit 1=first j ∧
      (literal j 0).testBit 24=second j := by decide +kernel
  have b : literal i z%2^132=literal i 0 := by
    rw [literal,literal]
    cases first i <;> cases second i <;> simp <;> omega
  have p := Match.same b
  rw [p 1 (by decide),p 24 (by decide)]
  exact a i

set_option maxRecDepth 12000 in
set_option maxHeartbeats 30000000 in
private theorem checked : ∀ i : State,
    check 1 42 (· == word i) init ⟨132,[literal i 0]⟩=true := by decide +kernel

theorem prime (i : State) (z : Nat) :
    legal init (literal i z)=true ∧ Holds (result init (literal i z)) i := by
  have b : literal i z%2^132=literal i 0 := by
    rw [literal,literal]
    cases first i <;> cases second i <;> simp <;> omega
  obtain ⟨a,t⟩ := sound (x:=literal i z) (p:=⟨132,[literal i 0]⟩)
    (List.mem_singleton.mpr b) (checked i)
  exact ⟨a,beq_iff_eq.mp t⟩

theorem prepare_size (fs : List Map) :
    width (prepare fs)=60+travel fs ∧ time (prepare fs)=150+duration fs := by
  obtain ⟨a,b,_⟩ := join init (text fs) (fun _ => false) 0
  rw [prepare,a,b,init_size.1,init_size.2]
  exact ⟨rfl,rfl⟩

theorem pair (fs : List Map) (i : State) (z : Nat) :
    legal (prepare fs) (literal i z)=true ∧
    Holds (result (prepare fs) (literal i z)) (compute fs i) := by
  obtain ⟨a,b⟩ := prime i z
  obtain ⟨u,v⟩ := run_ok b fs
  obtain ⟨_,_,_,c,d⟩ := join init (text fs) (fun _ => false) (literal i z)
  rw [prepare,c,d,a,u]
  exact ⟨rfl,v⟩

def rowOf (fs : List Map) (i : State) (z : Nat) (ops : List Instruction) :=
  full (prepare fs) (literal i z) ops

theorem sites (f g : List Map) (i : State) (z : Nat) (ops : List Instruction) :
    let fs := f++g
    let s := rowOf fs i z ops
    let n := origin (prepare fs)
    let k := distance (time (prepare fs))+travel g
    let y := run s (150+duration f)
    s (↑n+2)=first i ∧ s (↑n+25)=second i ∧
    y (↑k+4)=first (compute f i) ∧ y (↑k+36)=second (compute f i) := by
  let fs := f++g
  let r := rail (time (prepare fs)) (train ops probe)
  have a := visits (prime i z).2 f g r
  have c : run (start (prepare fs) r (literal i z)) 150=
      start (text fs) r (result init (literal i z)) := by
    rw [prepare,←init_size.2,part (prime i z).1]
  dsimp only
  rw [rowOf,full,load]
  refine ⟨?_,?_,?_⟩
  · rw [start,←shifts,shift,origin,show ∀ i j : Int,i+j-i=j by intros;omega]
    exact (operands i z).1
  · rw [start,←shifts,shift,origin,show ∀ i j : Int,i+j-i=j by intros;omega]
    exact (operands i z).2
  rw [moved,run_add,c]
  simp only [shift,Int.natCast_add,Int.add_assoc,
    show ∀ i j : Int,i+j-i=j by intros;omega]
  exact a

theorem encoded (fs : Code (List Map)) (i : Code State) (z : Code Nat)
    (ops : Code (List Instruction)) (w : List Bool) :
    let m := fun v => prepare (fs v)
    let n := fun v => origin (m v)
    let c := fun v => driver (m v) (ops v)
    let d := fun v => extent (m v) (ops v)
    (FeedRail.encoding n d c (fun v => literal (i v) (z v))).row w=
      rowOf (fs w) (i w) (z w) (ops w) := by
  apply Motion.programmed
  rw [(prepare_size _).2]
  have e := (lengths (fs w)).2.2.2
  omega

theorem timing (fs : List Map) (i : State) (z : Nat) (ops : List Instruction) :
    match verdict ops (first (compute fs i)) with
    | none => ¬alarm.eventually (rowOf fs i z ops)
    | some n => First (rowOf fs i z ops) (deadline (150+duration fs)+(100*n+1)) := by
  obtain ⟨u,v⟩ := pair fs i z
  rw [←(prepare_size _).2]
  exact Motion.schedule u v.tag ops

theorem accepts_literal (fs : List Map) (a : State → Bool) (i : State) (z : Nat) :
    let b := select fs a
    if a (compute fs i) then First (rowOf b i z []) (deadline (150+duration b)+1)
    else ¬alarm.eventually (rowOf b i z []) := by
  have t := timing (select fs a) i z []
  rw [read] at t
  dsimp only
  cases e : a (compute fs i) <;> rw [e] at t <;> exact t

end Rule30.Watched.Control.Motion.Duet
