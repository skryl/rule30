import Rule30.TwoSixValveGridStage

/-!
Fixed-block execution with the same one-site selector. The table
and current command are finite. The layout recurrence has no
branch or digit input.
-/
namespace Rule30.Two.Six.Valve.Grid
open Ray (Table)
open Ray.Field (Board)
open Log (Entry)
open Cursor (Fits Layout Ticket Machine Ready)

variable {m : Nat} {s : Board} {c : Layout m} {p : Table m} {z : Entry m}

def prepare (p : Table m) (c : Layout m) (q : Relay.Stage) : Ticket m :=
  ⟨Echo.context q,Echo.time q.out,first c,c.width,Cursor.options p c.command.1 q.out⟩

def ticket (c : Layout m) (p : Table m) (s : Board) :=
  prepare p c (issue c p s)

def step (u : Machine m) (e : Bool) : Machine m :=
  let q := issue u.layout u.table u.board
  let t := ticket u.layout u.table u.board
  let v := q.out.input e
  ⟨u.table,t.update v,t.resume v⟩

theorem flags (h : Fits c s p z) (e : Bool) :
    Echo.Correct (Echo.flags (issue c p s).out e) (Relay.next p z e) := by
  have a := (path h).carries
  have l := (h.active.ready.data.ok.step p).2 0
  have g := (h.active.ready.data.ok.step p).1
  intro x
  rw [Echo.flags,Echo.output,a.low,a.middle,a.high]
  simp only [Relay.next,Relay.adjust]
  generalize (Finite.step p z).2=xs at g l ⊢
  cases xs with
  | nil => simp at g
  | cons i xs =>
    exact (show ∀ d : Fin 6, ∀ e x : Bool,
      let b := d.val.testBit 0 ^^ e
      (Echo.Flags.mk b (d.val.testBit 2 || (d.val.testBit 1 ^^ b))).get x=
        zero (Relay.value d.val e) x by decide) ⟨i,l⟩ e x

private theorem candidate {v : Relay.Port} {u : Entry m} {e : Bool}
    (p : Table m) (g : Echo.Correct (Echo.flags v e) u) :
    (Cursor.options p u.1 v).pick (Echo.sample v e)=select u.1 (data u.2 0) (p u.1) := by
  have f := g (Ray.selects (p u.1))
  simp only [Echo.Flags.get,Echo.flags,Echo.read] at f
  rw [Cursor.selection,Cursor.command,f,Valve.selection]

theorem decision (h : Fits c s p z) (e : Bool) :
    let u := Relay.next p z e
    let v := (issue c p s).out
    (Cursor.options p c.command.1 v).pick (Echo.sample v e)=select u.1 (data u.2 0) (p u.1) := by
  have a : c.command.1=(Relay.next p z e).1 := by rw [h.move];rfl
  dsimp only
  rw [a]
  exact candidate p (flags h e)

theorem early (h : Fits c s p z) (e : Bool) :
    let q := issue c p s
    ∃ n, Echo.time q.out≤n ∧ q.run e=(q.out.input e).after n := by
  have f := path h
  obtain ⟨n,b,y⟩ := f.after e
  refine ⟨n,?_,y⟩
  have v : 0<Ray.ROM.length m := by unfold Ray.ROM.length;omega
  have u := f.carries.valid e
  have t : Echo.time (issue c p s).out≤2 := (Echo.bounds ..).2
  by_cases l : n=1
  · have a := (f.live e).ready
    have g := (a.rom _ v).trans ((h.active.ready.rom _ v).symm.trans (f.carries.first e).symm)
    rw [y,l,Board.read,u.stable] at g
    have d := (u.rays 0).1
    rw [Nat.one_mul,Nat.pow_zero] at d
    exact False.elim (d g)
  omega

private theorem explicit (c : Layout m) (p : Table m) (q : Relay.Stage) (e : Bool) :
    let t := prepare p c q
    let v := q.out.input e
    t.resume v=Cursor.finish q (first c) e ∧
      t.update v=Layout.mk (first c+c.width+1) (c.width+1)
        ((Cursor.options p c.command.1 q.out).pick (Echo.sample q.out e)) :=
  ⟨rfl,rfl⟩

theorem update (h : Fits c s p z) (e : Bool) :
    let q := issue c p s
    let t := ticket c p s
    let v := q.out.input e
    t.resume v=q.run e ∧ Fits (t.update v) (q.run e) p (Relay.next p z e) := by
  dsimp only
  have f := path h
  have g : (Relay.next p z e).2.length=c.width+1 := by
    have a (xs : List Nat) : (Relay.modify e xs).length=xs.length := by cases xs <;> rfl
    simp only [Relay.next,Relay.adjust,Finite.step,a,Six.length,h.width]
  have t := decision h e
  dsimp only at t
  rw [ticket,(explicit c p (issue c p s) e).1,(explicit c p (issue c p s) e).2]
  refine ⟨(f.result e).1,f.live e,(f.result e).2.symm,g.symm,?_⟩
  dsimp only
  exact t

variable {u : Machine m}

theorem board (h : Ready u p z) (e : Bool) :
    (step u e).board=(issue u.layout p u.board).run e := by
  simp only [step,h.table]
  exact (update h.fit e).1

theorem forward (h : Ready u p z) (e : Bool) : Ready (step u e) p (Relay.next p z e) := by
  refine ⟨h.table,?_⟩
  rw [board h]
  simp only [step,h.table]
  exact (update h.fit e).2

theorem signal (h : Ready u p z) (e : Bool) :
    (step u e).board.read (alarm (Ray.ROM.length m) u.layout.count)=
      bit p (Relay.next p z e).1 := by
  rw [board h,(path h.fit).signal,h.fit.move]
  rfl

theorem positive (h : Ready u p z) :
    ∃ k, 0<k ∧ (step u false).board=u.board.after k := by
  obtain ⟨i,a,t⟩ := (path h.fit).before
  obtain ⟨j,b,y⟩ := (path h.fit).after false
  refine ⟨i+j,by omega,?_⟩
  rw [board h,y,Relay.Port.input,if_neg (by decide),t,Log.after_add]

end Rule30.Two.Six.Valve.Grid
