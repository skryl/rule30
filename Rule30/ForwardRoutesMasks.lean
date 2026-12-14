import Rule30.ForwardRoutesPlans

/-!
Check the two phase schedules in parallel on all assignments. Each
column has one bit in each of the sixteen disjoint cones. The bit
projection below transfers these packed equalities back to ordinary
four-cell samples.
-/
namespace Rule30.ForwardRoutes
open ForwardReach

def stripe : Nat → Nat
  | 0 => 0
  | n+1 => ((stripe n) <<< 4264) ||| 1

def mask := stripe 16

def lanePos (j : Fin 16) := 4264*(15-j.val)

def fill (v : Bool) := if v then mask else 0

structure Columns where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  deriving DecidableEq

def columns (p : Fin 32) (t : Nat) : Columns :=
  let z := evolve (batch (ForwardCarry.driver p true)) t
  ⟨z >>> 3,z >>> 2,z >>> 1,z⟩

def Columns.project (w : Columns) (j : Fin 16) : Cells :=
  let i := lanePos j
  ⟨w.a.testBit i,w.b.testBit i,w.c.testBit i,w.d.testBit i⟩

def Columns.keep (w : Columns) (m : Nat) : Columns :=
  ⟨w.a &&& m,w.b &&& m,w.c &&& m,w.d &&& m⟩

def Columns.filter (w : Columns) (e : Bool) := (w.a ^^^ fill (!e)) &&& mask

def Columns.merged (w : Columns) (t : Plan) : Columns :=
  let q := w.b ^^^ fill t.swap
  let c := w.c ^^^ q
  ⟨w.a ^^^ mask,w.b,c,w.d ^^^ q ^^^ mask ^^^ c ^^^ fill t.sign⟩

def Columns.cOut (w : Columns) (i : Fin 32) :=
  w.c ^^^ (fill (i.val.testBit 0)) ^^^ (fill (i.val.testBit 1) &&& w.b)

def Columns.next (w : Columns) (i : Fin 32) : Columns :=
  let top := w.d ^^^ (fill (i.val.testBit 2)) ^^^ (fill (i.val.testBit 3) &&& w.b)
    ^^^ (fill (i.val.testBit 4) &&& w.c)
  ⟨w.a ^^^ mask,w.b ^^^ mask,w.cOut i,top⟩

def Packed (p : Fin 32) (x e : Bool) (i : Fin 32) :=
  let t := plan p x
  let u := t.readC e
  let y := t.correct e i
  let f := t.finish e i
  let w := columns p t.load
  let m := w.filter e
  let r := w.merged t
  t.route < u ∧ u < y ∧ y < f ∧ f ≤ 2037 ∧
  (columns p u).keep m = r.keep m ∧
  (columns p y).keep m = ({ r with c := w.cOut i } : Columns).keep m ∧
  (columns p f).keep m = (w.next i).keep m

def Checked (p : Fin 32) := (∀ x, Early p x) ∧ (∀ x e i, Packed p x e i)

theorem lane (j : Fin 16) : mask.testBit (lanePos j) = true := by
  exact (show ∀ k, mask.testBit (lanePos k) = true by decide +kernel) j

theorem filled (a : Bool) (j : Fin 16) : (fill a).testBit (lanePos j) = a := by
  cases a
  · simp [fill]
  · exact lane j

theorem project (p : Fin 32) (j : Fin 16) (t : Nat) :
    (columns p t).project j = entry p j t := by
  simp only [Columns.project,columns,entry,sample,extract,bits,lanePos,
    Nat.testBit_shiftRight,Nat.add_comm (4264*(15-j.val)),Nat.zero_add]

theorem Columns.kept {u v : Columns} {m : Nat} (j : Fin 16)
    (h : m.testBit (lanePos j) = true) (s : u.keep m = v.keep m) :
    u.project j = v.project j := by
  have e := congrArg (fun z => z.project j) s
  simpa only [keep,project,Nat.testBit_and,h,Bool.and_true] using e

theorem Columns.enabled (w : Columns) (j : Fin 16) :
    (w.filter (w.project j).a).testBit (lanePos j) = true := by
  simp only [filter,Nat.testBit_xor,Nat.testBit_and,filled,lane,project]
  cases w.a.testBit (lanePos j) <;> rfl

theorem Columns.merged_ok (w : Columns) (t : Plan) (j : Fin 16) :
    (w.merged t).project j = t.merge (t.select (w.project j)) := by
  simp only [merged,project,Plan.merge,Plan.select,Nat.testBit_xor,filled,lane,
    Bool.xor_true,Bool.xor_not]

theorem Columns.next_ok (w : Columns) (i : Fin 32) (j : Fin 16) :
    (w.next i).project j = update i (w.project j) := by
  simp only [next,project,update,cOut,upC,upD,Nat.testBit_xor,Nat.testBit_and,
    filled,lane,Bool.xor_true]

theorem unpack {p : Fin 32} (h : Checked p) : Valid p := by
  refine ⟨h.1,?_⟩
  intro x i j
  let t := plan p x
  let w := columns p t.load
  obtain ⟨a,b,c,d,u,v,z⟩ := h.2 x (w.project j).a i
  have k := w.enabled j
  have l := Columns.kept j k u
  have n := Columns.kept j k v
  have f := Columns.kept j k z
  have m : (w.merged t).project j = t.merge (t.select (w.project j)) := w.merged_ok t j
  have r : (w.next i).project j = update i (w.project j) := w.next_ok i j
  change (columns p (t.correct (w.project j).a i)).project j =
    { (w.merged t).project j with c := ((w.next i).project j).c } at n
  rw [←project p j t.load]
  refine ⟨a,b,c,d,?_,?_,?_⟩
  · rw [←project];exact l.trans m
  · rw [project,m,r] at n
    exact n
  · rw [←project];exact f.trans r

end Rule30.ForwardRoutes
