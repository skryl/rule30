import Rule30.DoubleRelayReelFour

/-!
In the two nonconstant cycles a one-cell edit of the physical row
gives the other code of that cycle. A separate intervention one tick
into a turn changes the B reading and regenerates a different complete
packet. The latter intervention can stop and restart the same ring.
-/
namespace Rule30.DoubleRelay.Reel.Four
open Packet Routing Routing.Op
open Plan.Packed (join)
set_option Elab.async false

def replace (x : Row) (s : State) : Row := fun i =>
  if 0≤i ∧ i<16 then (code s).testBit i.toNat else x i

variable {x : Row} {s : State}

theorem outside (x : Row) (s : State) (i : Int) (l : i<0 ∨ 16≤i) :
    replace x s i=x i := if_neg (by omega)

theorem Live.substitute (h : Live x s) (k : Nat) (z : State) :
    Live (replace (frame x k) z) z := by
  refine ⟨fun i l => (outside _ _ i (Or.inl l)).trans ((h.again k).left i l),?_⟩
  intro i hi
  rw [replace,if_pos (by omega)]
  simp

theorem Live.restart (h : Live x s) (k : Nat) (z : State) (j : Nat) :
    read (frame (replace (frame x k) z) j)=states z j :=
  ((h.substitute k z).again j).here.read

/-- The five states reached from every start within two steps. -/
inductive Mode where
  | off | seven | thirteen | eleven | fourteen
  deriving DecidableEq

namespace Mode
def value : Mode → State
  | off => (false,false,false,false)
  | seven => (false,true,true,true)
  | thirteen => (true,true,false,true)
  | eleven => (true,false,true,true)
  | fourteen => (true,true,true,false)
def next : Mode → Mode
  | off => off
  | seven => thirteen
  | thirteen => seven
  | eleven => fourteen
  | fourteen => eleven
def struck : Mode → Mode
  | off => seven
  | seven | thirteen => off
  | eleven => eleven
  | fourteen => fourteen

theorem moves (m : Mode) : update m.value=m.next.value := by cases m <;> rfl

theorem recurring (m : Mode) : m.next.next=m := by cases m <;> rfl

end Mode

def phase (band b : Bool) : Mode :=
  if band then (if b then .fourteen else .eleven) else (if b then .thirteen else .seven)

def flip (x : Row) (band : Bool) : Row := Recurrent.toggle x (if band then 14 else 15)

theorem only (x : Row) (band : Bool) (i : Int) :
    flip x band i ≠ x i ↔ i=if band then 14 else 15 := Recurrent.toggle_one _ _ _

theorem reverse (band b : Bool) (h : Live x (phase band b).value) :
    Live (flip x band) (phase band (!b)).value := by
  refine ⟨?_,?_⟩
  · intro i l
    rw [flip,Recurrent.toggle,if_neg (by split <;> omega)]
    exact h.left _ l
  · let j : Nat := if band then 14 else 15
    have z := Recurrent.changed h.here j
    have eq : code (phase band b).value ^^^ (1 <<< j)=code (phase band (!b)).value :=
      by cases band <;> cases b <;> decide +kernel
    rw [eq] at z
    cases band <;> exact z

theorem reversal (band b : Bool) (h : Live x (phase band b).value) (k : Nat) :
    ∃ c, Live (frame x k) (phase band c).value ∧
      Live (frame (flip x band) k) (phase band (!c)).value := by
  have e : ∃ c, states (phase band b).value k=(phase band c).value ∧
       states (phase band (!b)).value k=(phase band (!c)).value := by
    induction k with
    | zero => exact ⟨b,rfl,rfl⟩
    | succ k ih =>
      obtain ⟨d,a,c⟩ := ih
      refine ⟨!d,?_⟩
      rw [states,states,a,c,Mode.moves,Mode.moves]
      cases band <;> cases d <;> exact ⟨rfl,rfl⟩
  obtain ⟨c,a,d⟩ := e
  refine ⟨c,?_⟩
  rw [← a,← d]
  exact ⟨h.again k,(reverse band b h).again k⟩

/-- Intervene only on the live reading of !B. Advance the remaining
four physical ticks, then translate to the next packet origin. -/
def pulse (x : Row) : Row := Recurrent.toggle (run x 1) 13
def triggered (x : Row) : Row := fun i => run (pulse x) 4 (i-3)

theorem pulseOnly (x : Row) (i : Int) : pulse x i ≠ run x 1 i ↔ i=13 :=
  Recurrent.toggle_one _ _ _

theorem pulseRead (x : Row) : pulse x 13=(read x).2.1 := by
  simp [pulse,Recurrent.toggle,read]

private def edited (s : State) (r : Nat) :=
  evolve (evolve (join 1 24 (join 1 8 175 (code s)) r) 1 ^^^ (1 <<< 20)) 4

private theorem check (m : Mode) (r : Fin 4) :
    agree 16 (edited m.value r.val) (code m.struck.value)=true := by
  cases m <;> decide +revert +kernel

theorem Live.trigger {m : Mode} (h : Live x m.value) : Live (triggered x) m.struck.value := by
  constructor
  · intro i hi
    have l : ∀ j, j<13 → pulse x j=run x 1 j := fun j lt => if_neg (by omega)
    have a := leftSame l 4 (i-3) (by omega)
    rw [← run_add,show (1:Nat)+4=5 by decide] at a
    have e := h.step.left i hi
    change run x 5 (i+(5:Int)-8)=_ at e
    rw [show i+(5:Int)-8=i-3 by omega] at e
    exact a.trans e
  · have u : Has x (-8) 8 175 := present.other h.left
    have v : Has x (-8) 24 (join 1 8 175 (code m.value)) := u.append h.here
    obtain ⟨r,p⟩ := more v 2
    have w : Has (pulse x) (-7) 24
        (evolve (join 1 24 (join 1 8 175 (code m.value)) r.val) 1 ^^^ (1 <<< 20)) :=
      Recurrent.changed (p.after (m:=24) 1 (by decide)) 20
    have q := (w.after (m:=16) 4 (by decide)).replace (Nat.le_refl _) (check m r)
    intro j hj
    rw [q j hj,triggered]
    congr 1
    omega

end Rule30.DoubleRelay.Reel.Four
