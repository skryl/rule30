import Rule30.WatchMotionWall

/-!
Any moving program which finishes with a tag can be read at the
stationary 01 detector. The full continuation is a normal accumulator
program. There is no test at a specially chosen observation time.
-/
namespace Rule30.Watched.Control.Motion

open Store FeedRail
open Twelve.Guard (countFor deadline)

def distance (t : Nat) := 12*countFor t
def rail (t : Nat) (cs : List Nat) :=
  FeedRail.insert (distance t) (Twelve.pack (countFor t) 0)
    (tape (Twelve.program (countFor t) cs))

def load (m : Program) (x : Nat) (cs : List Nat) :=
  shift (distance (time m)) (start m (rail (time m) cs) x)

def answer (m : Program) (x : Nat) :=
  Twelve.register (Twelve.after (result m x) (countFor (time m)))

def full (m : Program) (x : Nat) (ops : List Instruction) :=
  load m x (train ops probe)

variable {m : Program} {x : Nat} {q : Bool}

private theorem match_blocks (x d : Nat) :
    Match (Twelve.pack d x) (Twelve.pack d 0) (12*d) := by
  intro j hj
  have f (z : Nat) : (Twelve.pack d z).testBit j=(1992:Nat).testBit (j%12) := by
    have k : Match (Twelve.pack d z >>> (12*(j/12))) 1992 12 :=
      Match.same (Twelve.count d z (by omega))
    have u := k (j%12) (by omega)
    rw [Nat.testBit_shiftRight,show 12*(j/12)+j%12=j by omega] at u
    exact u
  rw [f,f]

theorem landing (a : legal m x=true) (cs : List Nat) :
    Gap (load m x cs) (time m)
      (Twelve.start (countFor (time m)) (countFor (time m)) (result m x) cs) := by
  apply Twelve.Guard.buffered (d:=countFor (time m)) (by unfold countFor;omega)
  rw [load,moved,journey a]
  exact FeedRail.place _ (match_blocks _ _) (Twelve.extract _ _)

theorem deliver (a : legal m x=true) (h : Twelve.Tag (result m x) q) (cs : List Nat) :
    Held (answer m x) q ∧ Gap (load m x cs) (deadline (time m)) (input cs (answer m x)) := by
  obtain ⟨u,v⟩ := Twelve.transfer h (countFor (time m)) cs
  rw [Twelve.phase,decide_eq_false (by unfold countFor;omega : ¬countFor (time m)%2=1),
    Bool.xor_false] at u
  exact ⟨u,(landing a cs).trans v⟩

theorem schedule (a : legal m x=true) (h : Twelve.Tag (result m x) q)
    (ops : List Instruction) :
    match verdict ops q with
    | none => ¬alarm.eventually (full m x ops)
    | some i => First (full m x ops) (deadline (time m)+(100*i+1)) := by
  obtain ⟨u,g⟩ := deliver a h (train ops probe)
  have k := exact_time ops u
  cases e : verdict ops q <;> rw [e] at k
  · exact mt g.eventual.mp k
  rename_i i
  exact g.completes (n:=100*i+1) k

def spanFor (t : Nat) (ops : List Instruction) :=
  155*(3*countFor t+9+10*ops.length)

theorem final_ground (t : Nat) (ops : List Instruction) :
    Ground (rail t (train ops probe)) (distance t+spanFor t ops) := by
  have a : (Twelve.program (countFor t) (train ops probe)).length=
      30*countFor t+90+100*ops.length := by
    rw [Twelve.program,List.length_append,Twelve.time,List.length_append,
      Twelve.send_time,Store.duration,show (plan probe).length=60 by decide];omega
  have b : span (Twelve.program (countFor t) (train ops probe))=spanFor t ops := by
    rw [span,a,spanFor];omega
  rw [rail,←b]
  apply Ground.prepend
  exact Control.fixed _ (by omega)

def extent (m : Program) (ops : List Instruction) :=
  width m+186*(time m/2)+(distance (time m)+spanFor (time m) ops)
def origin (m : Program) := width m+distance (time m)
def driver (m : Program) (ops : List Instruction) :=
  compile m (rail (time m) (train ops probe))

theorem programmed (m : Code Program) (x : Code Nat) (ops : Code (List Instruction))
    (w : List Bool) (even : time (m w)%2=0) :
    let n := fun v => origin (m v)
    let c := fun v => driver (m v) (ops v)
    let a := fun v => extent (m v) (ops v)
    (FeedRail.encoding n a c x).row w=full (m w) (x w) (ops w) := by
  dsimp only
  rw [FeedRail.encoded _ _ _ _ _ (fixed (final_ground _ _) _ even),origin,shifts]
  rfl

end Rule30.Watched.Control.Motion
