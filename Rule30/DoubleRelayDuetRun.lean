import Rule30.DoubleRelayDuetStream

/-!
The final slot reads the two generated digits, writes their increment,
and accepts a fresh pair or exhaustion according to any four-way
restart table. The western program depends on the two older words
and that table only. Its final slot is identical in every round.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Admission.Fresh.KillPin.Duet
open Ring (packet seen)
set_option Elab.async false

/-- After exhaustion use a rejected pair to keep physical label zero
absorbing. If the table is total this case cannot occur. -/
def missing (f : Renew.Route) : Bits :=
  if f (false,false)=none then (false,false)
  else if f (true,false)=none then (true,false)
  else if f (false,true)=none then (false,true)
  else (true,true)

def stage (f : Renew.Route) : Pass :=
  ⟨fun q => (read straight q).getD (missing f),fun v => send entry (f (previous v))⟩
def job (w : Word) (f : Renew.Route) (i : Nat) :=
  if i+1=turns w then Card.dual (stage f)
  else Card.direct (instruction w f i)
def schedule (s : Supply) (f : Renew.Route) : Card.Program
  | 0 => Card.direct id
  | n+1 => job (old s (n/turns s.later)) f (n%turns s.later)
def state (s : Supply) (f : Renew.Route) (z : Bits) (n : Nat) := result s f z (n-1)
def row (s : Supply) (f : Renew.Route) (z : Bits) :=
  Card.input (schedule s f) (send entry (some z))
def code (s : Supply) (f : Renew.Route) :=
  Card.compile (schedule s f) (1+turns s.later) (turns s.later) parse

variable (s : Supply) (f : Renew.Route) (z : Bits)

theorem missed (v : f z=none) : f (missing f)=none := by
  unfold missing
  split
  · assumption
  split
  · assumption
  split
  · assumption
  rcases z with ⟨a,b⟩
  cases a <;> cases b <;> first | contradiction | exact v

theorem silent {k : Nat} (v : Renew.spin f z k=none) : f (missing f)=none := by
  induction k with
  | zero => contradiction
  | succ k ih =>
    rw [Renew.spin] at v
    cases e : Renew.spin f z k with
    | none => exact ih e
    | some w =>
      rw [e] at v
      exact missed f w v

theorem plain (w : Word) (i : Nat) (l : i+1=turns w) : wire w i=straight := by
  rw [show i=resume w+3+5 by unfold resume;unfold turns at l;omega,emitting]
  rfl

theorem progress (w : Word) (i k : Nat) :
    let q := send (wire w i) (Renew.spin f z k)
    (job w f i).next q=instruction w f i q := by
  rw [job]
  split
  · rename_i l
    dsimp only
    rw [closing _ _ _ l,plain _ _ l]
    change send entry (f (previous (update ((read straight
      (send straight (Renew.spin f z k))).getD (missing f)))))=_
    rw [KillPin.inverse,(reverse _).1]
    cases e : Renew.spin f z k with
    | none => simp [silent f z e]
    | some v => rfl
  rfl

theorem path : Card.Path (schedule s f) (state s f z) := by
  rintro (_|n)
  · rfl
  rw [schedule]
  exact (progress f z (old s (n/turns s.later)) (n%turns s.later) (n/turns s.later)).trans
    (recurrence s f z n)

theorem begin : state s f z 0=send entry (some z) := first _ _ _

theorem repeats : Card.Repeats (schedule s f) (1+turns s.later) (turns s.later) := by
  refine ⟨positive _,?_⟩
  rintro (_|n) u
  · omega
  have e := Nat.div_pos (show turns s.later≤n by omega) (positive _)
  have l := Nat.div_pos (show turns s.later≤n+turns s.later by omega) (positive _)
  rw [show n+1+turns s.later=n+turns s.later+1 by omega]
  simp [schedule,old,show n/turns s.later≠0 by omega,show (n+turns s.later)/turns s.later≠0 by omega]

theorem encoded : (code s f).row (start s.initial z)=row s f z := by
  rw [code,(repeats _ _).built]
  have e : parse (start s.initial z)=send entry (some z) := by
    change send entry (some (unpack (pack z)))=_
    rw [unpacked]
  rw [e];rfl

theorem bound :
    let t := 7807*(1+turns s.later+turns s.later)
    ((code s f).data (start s.initial z)).length+(code s f).left.bits.length≤
      2+t+44+2^(2*t) :=
  Card.budget _ _ _ _ _

theorem common (w : Bits) (j : Int) (l : j< -2 ∨ 31<j) :
    row s f z j=row s f w j := Card.common _ _ _ _ l

theorem ready (n : Nat) : Card.Ready (schedule s f) n
    (run (row s f z) (7807*n)) (state s f z n) := by
  have a := (path s f z).reached n
  rwa [begin] at a

theorem arrived (n : Nat) : Job.Packet (run (row s f z) (packet n))
    (Card.tape (schedule s f) (n+1)) (result s f z n) := by
  have a := (path s f z).written n
  rw [begin] at a
  exact a

theorem reported (q : State) (t : Nat) :
    (Flash.alarm 27 q).fires (run (row s f z) t) ↔
      ∃ n,t=seen n ∧ result s f z n=q := by
  have a := (path s f z).detect q t
  rw [begin] at a
  exact a

theorem detector (t : Nat) :
    (Flash.alarm 27 0).fires (run (row s f z) t) ↔
      ∃ n,t=seen n ∧ Renew.spin f z (n/turns s.later)=none := by
  rw [reported]
  simp only [stopped]

theorem halts : (Flash.alarm 27 0).eventually (row s f z) ↔
    Halts CTS.next CTS.halted (CTS.initial (Renew.tag s.later f) (start s.initial z)) := by
  rw [Renew.halts]
  constructor
  · rintro ⟨t,a⟩
    obtain ⟨n,_,v⟩ := (detector _ _ _ _).mp a
    exact ⟨_,v⟩
  rintro ⟨k,a⟩
  exact ⟨_,(detector _ _ _ _).mpr ⟨index s k 0,rfl,by rwa [(clock _ _ _ (positive _)).1]⟩⟩

theorem ordinary (k i : Nat) (u : 0<i) (l : i<turns s.later) :
    ∃ g, schedule s f (index s k i)=Card.direct g := by
  cases i with
  | zero => omega
  | succ i =>
    rw [show index s k (i+1)=index s k i+1 by unfold index;omega,schedule,
      (clock _ _ _ (by omega : i<turns s.later)).1,
      (clock _ _ _ (by omega : i<turns s.later)).2,job,if_neg (by rw [count];omega)]
    exact ⟨_,rfl⟩

theorem early (k i : Nat) (u : 0<i) (l : i<turns s.later) :
    Job.Early (run (row s f z) (Ring.written (index s k i)))
      (Card.tape (schedule s f) (index s k i+1))
      (result s f z (index s k i)) := by
  obtain ⟨g,e⟩ := ordinary s f k i u l
  have a := ready s f z (index s k i)
  have b := a.prepared
  have v := path s f z (index s k i)
  rw [e] at b v
  have t := Job.initial (f:=g) b a.2
  change g _=_ at v
  rw [←run_add,v] at t
  exact t

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Admission.Fresh.KillPin.Duet
