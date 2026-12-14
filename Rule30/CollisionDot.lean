import Rule30.CollisionIndex

/-!
Lookup by the integer dot product of two independent binary vectors.
No gate of the initializer sees both members of an input pair. The
register reads the first bit, then executes conditional delays driven
by the second bit. The accumulated delay indexes a third array.
-/
namespace Rule30.Collision.Dot
open Packet Plan.Packed Ruler Weighted
open Chain (Pair on)
open Address (FirstAt)

/-- Selectors use the first input alone. The five delays use only the
second. The two selectors at the ends restore the register. -/
def group (a b : Bool) : List Op :=
  let s : Op := if a then 1 else 0
  let p := if b then plus else 1
  [s,1,1,p,1,p,1,p,1,p,1,p,1,s]

def program (w : List Pair) := w.flatMap fun p => group p.1 p.2

def dot : List Pair → Nat
  | [] => 0
  | p::w => (on p).toNat + dot w

theorem bound (w : List Pair) : dot w ≤ w.length := by
  induction w with
  | nil => exact Nat.le_refl 0
  | cons p w ih =>
    rw [dot,List.length_cons]
    cases on p <;> simp <;> omega

theorem one (a b : Bool) :
    result 1 (group a b)=1 ∧ duration 1 (group a b)=3024+60*(a && b).toNat ∧
    cells (group a b)=4564 := by
  decide +revert +kernel

private theorem append (cs ds : List Op) (q : Q) :
    result q (cs++ds)=result (result q cs) ds ∧
    duration q (cs++ds)=duration q cs+duration (result q cs) ds ∧
    cells (cs++ds)=cells cs+cells ds := by
  induction cs generalizing q with
  | nil => simp [result,duration,cells]
  | cons c cs ih =>
    obtain ⟨a,b,e⟩ := ih (act c q)
    simp only [List.cons_append,result,duration,cells,a,b,e,Nat.add_assoc,and_self]

theorem delay (w : List Pair) :
    result 1 (program w)=1 ∧ duration 1 (program w)=3024*w.length+60*dot w ∧
    cells (program w)=4564*w.length := by
  induction w with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons p w ih =>
    obtain ⟨a,b,e⟩ := append (group p.1 p.2) (program w) 1
    obtain ⟨u,v,g⟩ := one p.1 p.2
    rw [show program (p::w) = group p.1 p.2 ++ program w by rfl,
      a,b,e,u,v,g,ih.1,ih.2.1,ih.2.2,List.length_cons,dot,on]
    exact ⟨rfl,by omega,by omega⟩

def load (w : List Pair) (data : List Bool) := Index.load (3024*w.length) (program w) data

def tick (w : List Pair) := Index.tick (3024*w.length) (dot w)

/-- The first detector hit carries the selected bit and all later words. -/
theorem select (w : List Pair) (u v : List Bool) (index : u.length=dot w) :
    let x := load w (u++v)
    FirstAt x 12 (tick w) ∧ Chain.Tape (run x (tick w)) 12 (Index.memory v) := by
  have b := bound w
  unfold load tick
  rw [← index]
  exact Index.select _ _ _ _ (delay w).1 (by rw [index];exact (delay w).2.1) (by omega)

/-- Physical memory lookup by the integer dot product, followed by two
updates at a second fixed station. -/
theorem lookup (w : List Pair) (u v : List Bool) (d : Bool) (index : u.length=dot w) :
    let x := load w (u++d::v)
    let t := tick w
    FirstAt x 12 t ∧ run x t (-110) = d ∧ run x t (-102) = (!d) ∧
      run x (t+82) (-21) = true ∧ run x (t+82) (-20) = d ∧
      run x (t+82) (-19) = false ∧ run x (t+83) (-20) = (!d) := by
  have b := bound w
  unfold load tick
  rw [← index]
  exact Index.lookup _ _ _ _ _ (delay w).1 (by rw [index];exact (delay w).2.1) (by omega)


private theorem cut {x : Row} {j : Int} {w : List Pair} (u v : List Op)
    (h : Route.Tape x j w (u++v)) : Route.Tape x (j-cells u) w v := by
  induction u generalizing j with
  | nil => simpa only [cells,Int.natCast_zero,Int.sub_zero] using h
  | cons c u ih =>
    rw [cells,Int.natCast_add,← Int.sub_sub]
    exact ih h.2

def Slice (x : Row) (j : Int) : List Op → Prop
  | [] => True
  | c::cs => Has x (j-width c) (width c) (code c) ∧ Slice x (j-width c) cs

private theorem sliced {x : Row} {j : Int} {w : List Pair} (u v : List Op)
    (h : Route.Tape x j w (u++v)) : Slice x j u := by
  induction u generalizing j with
  | nil => trivial
  | cons c u ih => exact ⟨h.1,ih h.2⟩

def selector (a : Bool) : Op := if a then 1 else 0

def body (b : Bool) : List Op :=
  let p := if b then plus else 1
  [1,1,p,1,p,1,p,1,p,1,p,1]

def start (n : Nat) : Int := 12+60*↑(Index.guards (3024*n))+1540*↑n

/-- At every input pair, the outer packets use only the first bit
and the intervening twelve packets use only the second. Their positions
depend only on the lengths, independent of all data and input values. -/
theorem wired (u v : List Pair) (a b : Bool) (data : List Bool) :
    let w := u++(a,b)::v
    let x := load w data
    let j := start w.length-4564*↑u.length
    Slice x j [selector a] ∧ Slice x (j-326) (body b) ∧ Slice x (j-4238) [selector a] := by
  let w := u++(a,b)::v
  let x := load w data
  let j := start w.length-4564*↑u.length
  have h : Route.Tape x (start w.length) (Index.tape (3024*w.length) data)
      (program u++group a b++program v) := by
    rw [List.append_assoc,show program u++(group a b++program v)=program w by
      simp [program,w],show start w.length=Index.origin (3024*w.length) (program w) by
        unfold start Index.origin;rw [(delay w).2.2];omega]
    exact (Route.prepare _ _ _ _).1
  rw [List.append_assoc] at h
  have r := cut (program u) (group a b++program v) h
  rw [(delay u).2.2,Int.natCast_mul] at r
  change Route.Tape x j _ ([selector a]++(body b++([selector a]++program v))) at r
  have s := cut [selector a] _ r
  rw [show cells [selector a]=326 by cases a <;> rfl] at s
  have t := cut (body b) _ s
  rw [show cells (body b)=3912 by cases b <;> rfl,
    show j-↑(326:Nat)-↑(3912:Nat)=j-4238 by omega] at t
  exact ⟨sliced [selector a] _ r,sliced (body b) _ s,sliced [selector a] _ t⟩

end Rule30.Collision.Dot
