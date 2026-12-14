import Rule30.WatchCargo

/-!
A finite program with a fixed period-155 left tail. The final high
pulse keeps an arriving odd word from reporting. Thirty ticks later
its carried bit has been loaded into the ordinary NAND accumulator.
-/
namespace Rule30.Watched.Control.Twelve

open Store

def send : List Bool := true::plan [0,0,4,3,5,3,3,3]

def launchBits (bits : List Bool) (x : Nat) := build (tape bits) x

theorem send_time : send.length=30 := by decide +kernel

theorem execute {bits : List Bool} {x : Nat} (h : allowed bits x=true) (tail : List Bool) :
    Gap (launchBits (bits++tail) x) bits.length (launchBits tail (feed bits x)) := by
  induction bits generalizing x with
  | nil => exact Gap.refl _
  | cons c cs ih =>
    rw [allowed,Bool.and_eq_true] at h
    have a : c=false → x.testBit 0=false := by
      intro e
      simpa only [e,Bool.false_or,Bool.not_eq_true'] using h.1
    rw [launchBits,List.cons_append,tape,List.length_cons,Nat.add_comm,feed]
    exact (Gap.single _ _ _ a).trans (ih h.2)

private def seeds (q : Bool) := [pattern q,pattern q+8192]

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem table : ∀ q : Bool,
    Banks.check 14 (fun i => Replay.fits i q) send (seeds q)=true := by decide +kernel

variable {x : Nat} {q : Bool}

def register (x : Nat) := feed send x >>> 1

theorem unpack (h : Tag x q) (cs : List Nat) :
    Held (register x) q ∧
      Gap (launchBits (send++plan cs) x) 30 (input cs (register x)) := by
  have a : x%2^14∈seeds q := by
    unfold Tag at h
    simp [seeds]
    omega
  obtain ⟨i,j⟩ := Banks.certified send (plan cs) (by decide) a (table q)
  have t : Match (feed send x) (feed send x%2^14) 13 := (initial _ _).restrict (by decide)
  obtain ⟨u,v⟩ := Replay.sound t j
  refine ⟨v,?_⟩
  rw [input,register,low u]
  exact i

theorem overshoot (x : Nat) (cs : List Nat) :
    First (launchBits (send++plan cs) (block x)) 1 := by
  let tail := plan [0,0,4,3,5,3,3,3]++plan cs
  have g : Gap (launchBits (send++plan cs) (block x)) 1
      (launchBits tail (tick true (block x))) := Gap.single _ _ _ (by simp)
  have h : (tick true (block x)).testBit 0=true :=
    ((Match.same (n:=12) (x:=block x) (y:=1992) (by unfold block;omega)).tick true 0 (by decide))
  apply g.report
  rw [alarm_iff,launchBits,Control.center,Control.edge]
  exact ⟨rfl,h⟩

end Rule30.Watched.Control.Twelve
