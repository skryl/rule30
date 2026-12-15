import Rule30.DoubleTapePentRadixCause
import Rule30.DoubleTapeRemoteCode

/-!
Finite stationary programs use a single fixed terminal detector.
The western stock has period 101 and the eastern exterior is blank.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Radix.Alarm
open Prime (Reg Word val)
open Two.Feedback
set_option Elab.async false

def tape : List Pass → Row
  | [] => Five.Velocity.arm
  | a::ps => a.make (tape ps)

def time : List Pass → Nat
  | [] => 0
  | a::ps => a.period+time ps

def final : List Pass → Reg → Reg
  | [],q => q
  | a::ps,q => final ps (a.dest q)

def seed (ps : List Pass) (q : Reg) : Row := fun j =>
  if j< -2 then tape ps (j+2) else Pent.select (Pent.seed 4) (mode q) j
def Open (ps : List Pass) (x : Row) (q : Reg) := Down x (tape ps) ∧ Mode x (mode q)
def beginRow (ps : List Pass) (q : Reg) := shift (seed ps q) (-2)
def count (ps : List Pass) := Remote.index (time ps)
def input (ps : List Pass) (q : Reg) := shift (beginRow ps q) (Remote.site (count ps))
def arrival (ps : List Pass) := Remote.date (time ps) (count ps)
def digits (k : Nat) (d : Bool) (xs : Word) := xs.map (fun b => Pass.mk k d b)
def encoder (k : Nat) (d : Bool) :=
  Remote.encode 46 (fun xs => beginRow (digits k d xs) Prime.empty) (fun xs => time (digits k d xs))

variable {p : Pass} {ps us : List Pass} {q : Reg} {n : Nat} {x : Row}

theorem loaded (ps : List Pass) (q : Reg) : Open ps (seed ps q) q := by
  refine ⟨?_,((Pent.seed_ready 4).select (mode q)).copy fun _ _ => if_neg (by omega)⟩
  intro i hi
  rw [shift,seed,if_pos (by omega),show i+ -2+2=i by omega]

theorem Open.step (a : Open (p::ps) x q) : Open ps (run x p.period) (p.dest q) :=
  Pass.Installed.send (p:=p) (y:=tape ps) a

theorem Open.advance (a : Open (us++ps) x q) : Open ps (run x (time us)) (final us q) := by
  induction us generalizing x q with
  | nil => exact a
  | cons p us ih =>
    rw [time,run_add,final]
    exact ih a.step

theorem Open.terminal (a : Open ps x q) :
    Remote.Terminal (shift x (-2)) (time ps) (Rewrite.active (mode (final ps q))) := by
  have e : Open [] (run x (time ps)) (final ps q) :=
    Open.advance (us:=ps) (by simpa using a)
  constructor
  · rw [Remote.translated];exact e.1
  · rw [Remote.translated];exact (Rewrite.signal e.2).1
  rw [Remote.translated];exact (Rewrite.signal e.2).2

theorem terminal (ps : List Pass) (q : Reg) :
    Remote.Terminal (beginRow ps q) (time ps) (Rewrite.active (mode (final ps q))) :=
  (loaded ps q).terminal

theorem first (ps : List Pass) (q : Reg) (t : Nat) :
    Remote.First (input ps q) t ↔ t=arrival ps ∧ final ps q=Prime.empty := by
  rw [input,count,(terminal ps q).first (Nat.le_refl _)]
  simp [Rewrite.active,arrival,count,zero]

theorem eventually (ps : List Pass) (q : Reg) :
    Remote.alarm.eventually (input ps q) ↔ final ps q=Prime.empty := by
  rw [input,count,(terminal ps q).eventually (Nat.le_refl _)]
  simp [Rewrite.active,zero]

theorem duration (k : Nat) (d : Bool) (xs : Word) :
    time (digits k d xs)=(6684+44*k)*xs.length := by
  induction xs with
  | nil => simp [digits,time]
  | cons b xs ih =>
    change time (Pass.mk k d b::digits k d xs)=_
    rw [time,Pass.timing,ih,List.length_cons,Nat.mul_succ,Nat.add_comm]

theorem result (k : Nat) (d : Bool) (xs : Word) (q : Reg) :
    final (digits k d xs) q=Prime.finish d xs q := by
  induction xs generalizing q with
  | nil => rfl
  | cons b xs ih =>
    change final (Pass.mk k d b::digits k d xs) q=_
    rw [final,ih,Prime.finish];rfl

theorem encoded (k : Nat) (d : Bool) (xs : Word) :
    (encoder k d).row xs=input (digits k d xs) Prime.empty := by
  apply Remote.physical xs (terminal (digits k d xs) Prime.empty)
  intro j hi
  rw [beginRow,shift,seed,if_neg (by omega),Pent.blank _ _ (by omega)]

theorem exact (k : Nat) (xs : Word) (t : Nat) :
    let t₀ := (6684+44*k)*xs.length
    Remote.First ((encoder k true).row xs) t ↔
      t=Remote.date t₀ (Remote.index t₀) ∧ 3∣val xs := by
  rw [encoded,first,arrival,count,duration,result,Prime.divides]

theorem size (k : Nat) (d : Bool) (xs : Word) :
    ((encoder k d).data xs).length≤25*((6684+44*k)*xs.length)+2259 := by
  simp only [encoder,Remote.encode,List.length_ofFn]
  exact Nat.le_trans (Remote.linear 46 _).2 (by rw [duration];omega)

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Radix.Alarm
