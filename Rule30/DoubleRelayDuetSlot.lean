import Rule30.DoubleRelayDuetRead

/-!
A local invariant for an arbitrary starting round and offset.
It does not require a preimage of the present value under any
earlier restart. This permits causal tests at late writes even
for a non-surjective table.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Admission.Fresh.KillPin.Duet
set_option Elab.async false

def labelAt (s : Supply) (k i : Nat) (v : Option Bits) := send (wire (old s k) i) v
def rest (s : Supply) (f : Renew.Route) (k : Nat) :=
  Card.tape (schedule s f) (finished s k+1)
def slot (s : Supply) (x : Row) (k i : Nat) := run x (7807*(index s k i+1))
def last (s : Supply) := resume s.later+3+5
def stepTime (s : Supply) := 7807*turns s.later
def present (f : Renew.Route) (v : Option Bits) := v=none → f (missing f)=none
structure Slot (s : Supply) (f : Renew.Route) (k i : Nat) (v : Option Bits) (x : Row) : Prop where
  allowed : present f v
  ready : Card.Ready (schedule s f) (index s k i+1) x (labelAt s k i v)

variable {s : Supply} {f : Renew.Route} {k i j : Nat} {x : Row} {v : Option Bits} {z : Bits}

theorem startSlot (s : Supply) (f : Renew.Route) (z : Bits) (k i : Nat) (l : i<turns s.later) :
    Slot s f k i (Renew.spin f z k) (slot s (row s f z) k i) := by
  refine ⟨silent f z,?_⟩
  have u := ready s f z (index s k i+1)
  rw [state,Nat.add_sub_cancel,atTime _ _ _ _ _ l] at u
  exact u

theorem lastCount (s : Supply) : last s+1=turns s.later := by
  unfold last turns resume;omega

theorem lastIndex (s : Supply) (k : Nat) : index s k (last s)+1=finished s k := together _ _

theorem ordinarySlot (s : Supply) (f : Renew.Route) (k i : Nat) (l : i+1<turns s.later) :
    schedule s f (index s k i+1)=Card.direct (instruction (old s k) f i) := by
  rw [schedule,(clock _ _ _ (by omega : i<turns s.later)).1,
    (clock _ _ _ (by omega : i<turns s.later)).2,job,if_neg (by rw [count];omega)]

theorem closingSlot (s : Supply) (f : Renew.Route) (k : Nat) :
    schedule s f (finished s k)=Card.dual (stage f) := by
  have h := lastCount s
  rw [←lastIndex,schedule,(clock _ _ _ (by omega : last s<turns s.later)).1,
    (clock _ _ _ (by omega : last s<turns s.later)).2,job,if_pos (by rw [count];omega)]

theorem Slot.early (a : Slot s f k i v x) (l : i+1<turns s.later) :
    Job.Early (run x 663) (Card.tape (schedule s f) (index s k i+1+1))
      (labelAt s k (i+1) v) := by
  have u := a.ready.prepared
  rw [ordinarySlot _ _ _ _ l] at u
  have b := Job.initial (f:=instruction (old s k) f i) u a.ready.2
  rw [labelAt,advancing _ _ _ (by rwa [count])] at b
  exact b

theorem Slot.step (a : Slot s f k i v x) (l : i+1<turns s.later) :
    Slot s f k (i+1) v (run x 7807) := by
  have b := (a.early l).advance.returned
  rw [←run_add,←run_add,show index s k i+1=index s k (i+1) by unfold index;omega] at b
  exact ⟨a.allowed,b⟩

theorem Slot.to (a : Slot s f k i v x) (u : i≤j) (l : j<turns s.later) :
    Slot s f k j v (run x (7807*(j-i))) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le u
  clear u
  rw [Nat.add_sub_cancel_left]
  induction n with
  | zero => rw [Nat.mul_zero];exact a
  | succ n ih =>
    rw [Nat.mul_succ,run_add]
    exact (ih (by omega)).step l

theorem Slot.opened (a : Slot s f k (last s) v x) :
    Open (run x 673) ((stage f).lower (rest s f k)) ∧
      pair (run x 673)=v.getD (missing f) := by
  have u := a.ready.prepared
  rw [lastIndex,closingSlot] at u
  obtain ⟨l,m⟩ := Pass.opened (p:=stage f) u a.ready.2
  rw [labelAt,plain _ _ (by rw [count,lastCount])] at m
  simp only [stage,KillPin.inverse] at m
  exact ⟨l,m⟩

theorem Slot.final (a : Slot s f k (last s) v x) :
    Job.Packet (run x 884) (rest s f k) (send entry (v.bind f)) := by
  obtain ⟨l,m⟩ := a.opened
  have r := Pass.computed l
  rw [←run_add,m] at r
  change Job.Packet _ _ (send entry (f (previous (update (v.getD (missing f)))))) at r
  rw [(reverse _).1] at r
  cases v with
  | none =>
    rw [Option.getD_none,a.allowed rfl] at r
    exact r
  | some z => exact r

theorem Slot.next (a : Slot s f k (last s) v x) :
    Slot s f (k+1) 0 (v.bind f) (run x 7807) := by
  have g := a.final.returned
  rw [←run_add] at g
  refine ⟨?_,g⟩
  intro h
  cases v with
  | none => exact a.allowed rfl
  | some z => exact missed f z h

theorem Slot.round (a : Slot s f k 0 v x) :
    Slot s f (k+1) 0 (v.bind f) (run x (stepTime s)) := by
  have h := lastCount s
  have b := (a.to (j:=last s) (Nat.zero_le _) (by omega)).next
  rwa [←run_add,show 7807*(last s-0)+7807=stepTime s by unfold stepTime;omega] at b

theorem Slot.future (a : Slot s f k 0 (some z) x) (n : Nat) :
    Slot s f (k+n) 0 (Renew.spin f z n) (run x (stepTime s*n)) := by
  induction n with
  | zero => rw [Nat.mul_zero];exact a
  | succ n ih => rw [Nat.mul_succ,run_add,Renew.spin];exact ih.round

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Admission.Fresh.KillPin.Duet
