import Rule30.TwoSixValveCursorChoice

/-!
Read the program and active record once. All subsequent dispatches
use the two counters and one selected command. Both continuations
have exactly the same trajectories as the checked relay controller.
-/
namespace Rule30.Two.Six.Valve.Cursor
open Ray (Table)
open Ray.Field (Board)
open Log (Entry)

variable {m : Nat}

structure Machine (m : Nat) where
  table : Table m
  layout : Layout m
  board : Board

def load (s : Board) (m : Nat) : Machine m :=
  let c := plan s m
  ⟨Ray.ROM.decode s.read m,⟨c.count,c.width,c.pick (signal s m)⟩,s⟩

def boot (s : Board) : Σ m, Machine m := ⟨Log.arity s,load s (Log.arity s)⟩

def step (u : Machine m) (e : Bool) : Machine m :=
  let q := u.layout.issue u.board
  let t := prepare u.table u.layout q
  let v := q.out.input e
  ⟨u.table,t.update v,t.resume v⟩

structure Ready (u : Machine m) (p : Table m) (z : Entry m) : Prop where
  table : u.table=p
  fit : Fits u.layout u.board p z

variable {s : Board} {p : Table m} {z : Entry m} {u : Machine m}

theorem initial (h : Relay.Live s p z) : Ready (load s m) p z := by
  refine ⟨h.ready.table,h,?_,?_,?_⟩
  · simp only [load,info h.ready]
  · simp only [load,info h.ready]
  · simp only [load,chosen h.ready h.head]

theorem boot_eq (h : Relay.Live s p z) :
    boot s=Sigma.mk m (load s m) := by rw [boot,h.ready.arity]

theorem Ready.board (h : Ready u p z) (e : Bool) :
    (step u e).board=Relay.step u.board e := by
  simp only [step,h.table]
  exact (h.fit.update e).1

theorem Ready.forward (h : Ready u p z) (e : Bool) : Ready (step u e) p (Relay.next p z e) := by
  refine ⟨h.table,?_⟩
  rw [h.board]
  simp only [step,h.table]
  exact (h.fit.update e).2

theorem Ready.run (h : Ready u p z) (es : List Bool) :
    Ready (es.foldl step u) p (es.foldl (Relay.next p) z) ∧
      (es.foldl step u).board=es.foldl Relay.step u.board := by
  induction es generalizing u z with
  | nil => exact ⟨h,rfl⟩
  | cons e es ih =>
    have a := ih (h.forward e)
    rw [h.board] at a
    exact a

def advance (u : Machine m) := step u false

theorem Ready.orbit (h : Ready u p z) (n : Nat) :
    Ready (iterateSource advance u n) p (iterateSource (Finite.step p) z n) ∧
      (iterateSource advance u n).board=iterateSource ALU.dispatch u.board n := by
  induction n generalizing u z with
  | zero => exact ⟨h,rfl⟩
  | succ n ih =>
    have f := h.forward false
    rw [Relay.next,Relay.unchanged] at f
    obtain ⟨y,a⟩ := ih f
    rw [h.board,(Relay.cycle h.fit.active).normal] at a
    exact ⟨y,a⟩

variable (p : Table m) (c : Ray.State m)

def engine := load (Valve.boot (Log.input p c)) m
def state (n : Nat) := iterateSource advance (engine p c) n

theorem set_up : Ready (engine p c) p (Finite.initial c) :=
  initial ⟨Valve.live p c,reusable _ _⟩

theorem orbit (n : Nat) :
    Ready (state p c n) p (iterateSource (Finite.step p) (Finite.initial c) n) ∧
      (state p c n).board=Valve.here p c n := by
  obtain ⟨a,b⟩ := (set_up p c).orbit n
  exact ⟨a,b.trans (ALU.trace p c n)⟩

theorem full (n : Nat) :
    let u := state p c n
    let x := iterateSource (Two.step p) c n
    let y := iterateSource (Two.step p) c (n+1)
    u.table=p ∧ u.layout.width=c.x+c.y+1+n ∧ u.layout.command.1=y.pc ∧
      Log.arity u.board=m ∧
      Finite.view (Log.current u.board (Ray.ROM.length m) m)=Six.encode x := by
  have a := (orbit p c n).1
  have h := a.fit.active.ready
  obtain ⟨b,d,_,l⟩ := Finite.record p c n
  have t := (Finite.record p c (n+1)).1
  rw [Log.next_step (Finite.step p),Finite.step,b,d] at t
  dsimp only
  rw [a.table,a.fit.width,a.fit.move,l,h.data.read,Finite.view,b,d]
  exact ⟨rfl,rfl,t,h.arity,rfl⟩

def stop (u : Machine m) := u.table u.layout.command.1=.halt

theorem equivalent : Halts (Two.step p) (Two.stopped p) c ↔ ∃ n, stop (state p c n) := by
  have e (n : Nat) : stop (state p c n) ↔
      Two.stopped p (iterateSource (Two.step p) c (n+1)) := by
    have t := full p c n
    rw [stop,t.1,t.2.2.1]
    rfl
  constructor
  · rintro ⟨n,h⟩
    have u := Two.fixed h 1
    rw [iterateSource,iterateSource] at u
    exact ⟨n,(e n).mpr (by rw [Log.next_step,u];exact h)⟩
  rintro ⟨n,h⟩
  exact ⟨n+1,(e n).mp h⟩

end Rule30.Two.Six.Valve.Cursor
