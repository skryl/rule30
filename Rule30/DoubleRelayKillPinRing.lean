import Rule30.DoubleRelayKillPinMixed
import Rule30.DoubleRelayKillPinNand

/-!
Replace just the round-closing transformation with the physical
command rewrite. The two independent digits remain live through
the older word. Exhaustion is still exact at every physical tick.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Admission.Fresh.KillPin.Ring
set_option Elab.async false

def choice (d : Bool) (h : Test) : Test := fun z => d ^^ h z
def tag (d : Bool) (h : Test) := logic (choice d h)
def inspect (d : Bool) (h : Test) (w : Wire) (q : State) := ((read w q).map h).getD d
def job (word : Word) (d : Bool) (h : Test) (i : Nat) :=
  if i+1=turns word then Job.rewrite (inspect d h (wire word i)) d act
  else Job.direct (instruction word (tag d h) i)
def schedule (s : Supply) (d : Bool) (h : Test) : Job.Program
  | 0 => Job.direct id
  | n+1 => job (old s (n/turns s.later)) d h (n%turns s.later)
def state (s : Supply) (d : Bool) (h : Test) (z : Bits) (n : Nat) :=
  result s (tag d h) z (n-1)
def row (s : Supply) (d : Bool) (h : Test) (z : Bits) :=
  Job.input (schedule s d h) (send entry (some z))
def code (s : Supply) (d : Bool) (h : Test) :=
  Job.compile (schedule s d h) (1+turns s.later) (turns s.later) parse
def written (n : Nat) := 7807*n+663
def packet (n : Nat) := 7807*n+884
def spot (n : Nat) := 7807*n+659
def write (n : Nat) := 7807*n+689
def seen (n : Nat) := 7807*n+1339

variable (s : Supply) (d : Bool) (h : Test) (z : Bits)

theorem advance (w : Word) (i : Nat) (q : State) :
    (job w d h i).next q=instruction w (tag d h) i q := by
  rw [job]
  split
  · rename_i l
    rw [instruction,if_pos l]
    change act (d ^^ inspect d h (wire w i) q)=_
    unfold inspect
    cases e : read (wire w i) q with
    | none => cases d <;> rfl
    | some y =>
      change act (choice d h y)=send entry (logic (choice d h) y)
      rw [logic]
      cases choice d h y <;> rfl
  rfl

theorem path : Job.Path (schedule s d h) (state s d h z) := by
  rintro (_|n)
  · rfl
  rw [schedule,advance]
  exact recurrence s (tag d h) z n

theorem begin : state s d h z 0=send entry (some z) := first _ _ _

theorem repeats : Job.Repeats (schedule s d h) (1+turns s.later) (turns s.later) := by
  refine ⟨positive _,?_⟩
  rintro (_|n) u
  · omega
  have e := Nat.div_pos (show turns s.later≤n by omega) (positive _)
  have l := Nat.div_pos (show turns s.later≤n+turns s.later by omega) (positive _)
  rw [show n+1+turns s.later=n+turns s.later+1 by omega]
  simp [schedule,old,show n/turns s.later≠0 by omega,show (n+turns s.later)/turns s.later≠0 by omega]

theorem encoded : (code s d h).row (start s.initial z)=row s d h z := by
  rw [code,(repeats _ _ _).built]
  have e : parse (start s.initial z)=send entry (some z) := by
    change send entry (some (unpack (pack z)))=_
    rw [unpacked]
  rw [e];rfl

theorem bound :
    let t := 7807*(1+turns s.later+turns s.later)
    ((code s d h).data (start s.initial z)).length+(code s d h).left.bits.length≤
      2+t+44+2^(2*t) :=
  Job.budget _ _ _ _ _

theorem common (w : Bits) (j : Int) (l : j< -2 ∨ 31<j) :
    row s d h z j=row s d h w j := Job.common _ _ _ _ l

theorem ready (n : Nat) : Job.Ready (schedule s d h) n
    (run (row s d h z) (7807*n)) (state s d h z n) := by
  have a := (path s d h z).reached n
  rwa [begin] at a

theorem arrived (n : Nat) : Job.Packet (run (row s d h z) (packet n))
    (Job.tape (schedule s d h) (n+1)) (result s (tag d h) z n) := by
  have a := (path s d h z).written n
  rw [begin] at a
  exact a

theorem reported (q : State) (t : Nat) :
    (Flash.alarm 27 q).fires (run (row s d h z) t) ↔
      ∃ n,t=seen n ∧ result s (tag d h) z n=q := by
  have a := (path s d h z).detect q t
  rw [begin] at a
  exact a

theorem detector (t : Nat) :
    (Flash.alarm 27 0).fires (run (row s d h z) t) ↔
      ∃ n,t=seen n ∧ Renew.spin (tag d h) z (n/turns s.later)=none := by
  rw [reported]
  simp only [stopped]

theorem halts : (Flash.alarm 27 0).eventually (row s d h z) ↔
    Halts CTS.next CTS.halted (CTS.initial (Renew.tag s.later (tag d h)) (start s.initial z)) := by
  rw [Renew.halts]
  constructor
  · rintro ⟨t,a⟩
    obtain ⟨n,_,v⟩ := (detector _ _ _ _ _).mp a
    exact ⟨_,v⟩
  rintro ⟨k,a⟩
  exact ⟨_,(detector _ _ _ _ _).mpr ⟨index s k 0,rfl,by rwa [(clock _ _ _ (positive _)).1]⟩⟩

theorem ordinary (k i : Nat) (u : 0<i) (l : i<turns s.later) :
    ∃ f, schedule s d h (index s k i)=Job.direct f := by
  cases i with
  | zero => omega
  | succ i =>
    rw [show index s k (i+1)=index s k i+1 by unfold index;omega,schedule,
      (clock _ _ _ (by omega : i<turns s.later)).1,
      (clock _ _ _ (by omega : i<turns s.later)).2,job,if_neg (by rw [count];omega)]
    exact ⟨_,rfl⟩

theorem early (k i : Nat) (u : 0<i) (l : i<turns s.later) :
    Job.Early (run (row s d h z) (written (index s k i)))
      (Job.tape (schedule s d h) (index s k i+1))
      (result s (tag d h) z (index s k i)) := by
  obtain ⟨f,e⟩ := ordinary s d h k i u l
  have a := ready s d h z (index s k i)
  have b := a.prepared
  have v := path s d h z (index s k i)
  rw [e] at b v
  have t := Job.initial b a.2
  change f _=_ at v
  rw [←run_add,v] at t
  exact t

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Admission.Fresh.KillPin.Ring
