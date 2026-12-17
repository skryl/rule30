import Rule30.PentaTollSwiftWakeLatchDepth

/-!
Join the arbitrary-width arithmetic and the isolated stationary
loop on one orbit. Keep the same literal loading commands up to
the final receiving turn. The last sum then enables the two-turn
loop. The initial carry is the only varying bit when the input
word is fixed. Its western stock depends on the literal word.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Drive
open Rule30.Two.Feedback
open Chart (Pair)
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option maxRecDepth 5000

def delay (w : List Bool) := Switch.time (w.length+1)
def head (w : List Bool) := 3*w.length+2
def hand (p : Pair) := Latch.enter true p.2

def program (w : List Bool) : Toll.Program := fun k =>
  if k<head w then Switch.program w k
  else if k=head w then Key.burst.slot hand
  else Latch.program (k-Switch.finish w)

def state (c : Bool) (w : List Bool) (k : Nat) :=
  if k<Switch.finish w then Switch.state c w k
  else Latch.state true (Switch.high c w) (k-Switch.finish w)

def row (c : Bool) (w : List Bool) := Toll.row (program w) (Switch.latch c)

theorem width (w : List Bool) : Switch.finish w=head w+1 := by
  unfold Switch.finish head
  omega

theorem date (w : List Bool) : 69537*Switch.finish w=delay w := by
  unfold delay Switch.time Switch.finish
  omega

theorem start (c : Bool) (w : List Bool) : state c w 0=Switch.latch c := by
  rw [state,if_pos (by rw [width];omega),Switch.placed]

theorem tail (c : Bool) (w : List Bool) (k : Nat) :
    state c w (Switch.finish w+k)=Latch.state true (Switch.high c w) k := by
  rw [state,if_neg (by omega),Nat.add_sub_cancel_left]

theorem after (w : List Bool) (k : Nat) :
    program w (Switch.finish w+k)=Latch.program k := by
  rw [program,if_neg (by rw [width];omega),if_neg (by rw [width];omega),Nat.add_sub_cancel_left]

theorem runs (c : Bool) (w : List Bool) : Toll.Runs (program w) 0 (state c w) := by
  intro k
  rw [Nat.zero_add]
  rcases Nat.lt_trichotomy k (head w) with l|l|l
  · rw [state,if_pos (by rw [width];omega),state,if_pos (by rw [width];omega),
      program,if_pos l]
    intro x y h
    have a := @Switch.runs c w k x y
    rw [Nat.zero_add] at a
    exact a h
  · rw [l,←width,state,if_pos (by rw [width];omega),show head w=3*w.length+2 from rfl,
      Switch.receiver _ _ _ (by omega),Switch.last]
    rw [show Switch.finish w=Switch.finish w+0 from rfl,tail,Latch.initial,
      program,if_neg (by unfold head;omega),if_pos (by unfold head;omega)]
    exact Key.burst.carries hand _
  obtain ⟨m,rfl⟩ : ∃ m,k=Switch.finish w+m :=
    ⟨k-Switch.finish w,by rw [width];omega⟩
  rw [tail,Nat.add_assoc,tail,after]
  intro x y h
  have a := @Latch.runs true (Switch.high c w) m x y
  rw [Nat.zero_add] at a
  exact a h

def Ready (x : Row) (c : Bool) (w : List Bool) :=
  Toll.Ready x (program w) 0 (state c w 0)

theorem seeded (c : Bool) (w : List Bool) : Ready (row c w) c w := by
  rw [Ready,start]
  exact Toll.seed _ _

theorem periodic (w : List Bool) : Toll.Repeats (program w) (Switch.finish w) 2 := by
  refine ⟨by decide,fun i l => ?_⟩
  obtain ⟨k,rfl⟩ : ∃ k,i=Switch.finish w+k := ⟨i-Switch.finish w,by omega⟩
  rw [Nat.add_assoc,after,after]
  exact (Latch.cycle 0).2 _ (by omega)

def machine (w : List Bool) :=
  Toll.code (program w) (Switch.finish w) 2 (Switch.latch false)
    (fun input => Switch.latch (input.headD false))

theorem installed (c : Bool) (w : List Bool) :
    (machine w).row [c]=row c w := by
  have h := (periodic w).built (runs false w)
    (fun input => Switch.latch (input.headD false)) [c]
  rw [start] at h
  exact h

theorem western (w : List Bool) :
    Toll.supply (program w) (Switch.finish w)=Toll.supply Latch.program 0 := by
  have g (n k : Nat) :
      Toll.build (program w) (Switch.finish w+k) n=Toll.build Latch.program k n := by
    induction n generalizing k with
    | zero => rfl
    | succ n ih => rw [Toll.build,Toll.build,after,Nat.add_assoc,ih]
  funext i
  have e := g ((-i).toNat/69537+1) 0
  rw [Nat.add_zero] at e
  rw [Toll.supply,Toll.supply,e]

theorem received {x : Row} {c : Bool} {w : List Bool} (h : Ready x c w) :
    Latch.Ready (run x (delay w)) true (Switch.high c w) := by
  have u := Toll.Ready.after h (runs c w) (Switch.finish w)
  rw [Nat.zero_add,Toll.Ready,western,Rule30.HiddenTile.Holly.Home.period,date] at u
  have e := tail c w 0
  rw [Nat.add_zero] at e
  rw [e] at u
  exact u

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Drive
