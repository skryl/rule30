import Rule30.WatchDuetForever

/-!
Two independent truth tables write the registers simultaneously.
There is an optional expansion which preserves every answer and
keeps the left wall at a fixed absolute phase for every program.
-/
namespace Rule30.Watched.Control.Motion.Duet

open FeedRail Store

def gates (g h : Nat) (i : State) : State :=
  ⟨(g.testBit i.val).toNat+2*(h.testBit i.val).toNat,by
    cases g.testBit i.val <;> cases h.testBit i.val <;> decide⟩

theorem pair_of_gates (g h : Nat) (i : State) :
    first (gates g h i)=g.testBit i.val ∧ second (gates g h i)=h.testBit i.val := by
  simp only [gates,first,second]
  cases g.testBit i.val <;> cases h.testBit i.val <;> decide

theorem write_both (f r : List Map) (g h : Nat) (i : State) (z : Nat)
    (ops : List Instruction) :
    let fs := f++gates g h::r
    let s := rowOf fs i z ops
    let t := 150+duration (f++[gates g h])
    let x := distance (time (prepare fs))+travel r
    let old := compute f i
    run s t (↑x+4)=g.testBit old.val ∧ run s t (↑x+36)=h.testBit old.val := by
  have a := (sites (f++[gates g h]) r i z ops).2.2
  have b : compute (f++[gates g h]) i=gates g h (compute f i) := by
    clear a
    induction f generalizing i with
    | nil => rfl
    | cons u f ih => rw [List.cons_append,compute,compute];exact ih _
  rw [List.append_assoc,List.singleton_append,b,(pair_of_gates _ _ _).1,(pair_of_gates _ _ _).2] at a
  exact a

def expand : Script → List Map
  | [] => []
  | .merge::os => act .merge::act .merge::act .merge::act .merge::act .merge::expand os
  | o::os => act o::expand os

def align (fs : List Map) := expand (program fs)

theorem preserved (fs : List Map) (i : State) : compute (align fs) i=compute fs i := by
  have e : ∀ j : State,
      act .merge (act .merge (act .merge (act .merge (act .merge j))))=act .merge j := by decide
  have t (os : Script) (j : State) : compute (expand os) j=eval os j := by
    induction os generalizing j with
    | nil => rfl
    | cons o os ih =>
      cases o <;> simp only [expand,compute,eval,e,ih]
  rw [align,t,compiled]

theorem ten (fs : List Map) : duration (align fs)%10=0 := by
  have size (o : OpCode) : duration [act o]=time (packet o) := by
    have a : realize (act o)=[o] := by cases o <;> decide +kernel
    simp [duration,text,program,a,emit]
  have inc (o : OpCode) (ys : List Map) :
      duration (act o::ys)=time (packet o)+duration ys := by
    have u := (append [act o] ys).2.2
    rw [size,List.singleton_append] at u
    exact u
  have t (os : Script) : duration (expand os)%10=0 := by
    induction os with
    | nil => rfl
    | cons o os ih =>
      have k := packets o
      cases o <;> simp only [expand,inc] <;> simp only [Prod.mk.injEq] at k <;> omega
  exact t _

def leftSize (t : Nat) (ops : List Instruction) :=
  155*(6*(t/10)+3*Twelve.Guard.countFor t+9+10*ops.length)

theorem aligned (fs : List Map) (i : State) (z j : Nat) (ops : List Instruction)
    (hj : leftSize (150+duration (align fs)) ops≤j) :
    rowOf (align fs) i z ops (-↑j)=Control.ground 0 j := by
  let m := prepare (align fs)
  have d : time m=150+duration (align fs) := (prepare_size _).2
  have e := ten fs
  have t : time m%10=0 := by omega
  have p := Motion.fixed (final_ground (time m) ops) m (by omega)
  have b : width m+186*(time m/2)+(distance (time m)+spanFor (time m) ops)=
      width m+distance (time m)+leftSize (150+duration (align fs)) ops := by
    unfold spanFor leftSize
    rw [←d]
    omega
  rw [b] at p
  rw [rowOf,full,load,start,←shifts]
  exact FeedRail.aligned p hj

end Rule30.Watched.Control.Motion.Duet
