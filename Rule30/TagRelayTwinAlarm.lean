import Rule30.TagRelayTwinSource

/-! On the same orbit and at the same sensor, two distinct fixed
words report the earlier mark and actual queue exhaustion. -/
namespace Rule30.TagRelay.Veto.Twin
open HiddenTile HiddenTile.Holly HiddenTile.Holly.Home
open Rotor.Front.Pair.Compass.Siren (after)
open Radix.Station (Ready)
open QueueVeto (trial)

def target (u : Bool) := (report u).control
def alarm (u : Bool) := Scope.alarm (target u)
def heard (u : Bool) := Scope.heard (target u)
def Loaded (x : Row) (r s : Nat) (a b : Bool) :=
  Ready x (script r s) 0 (Head.triple a b true)
def status (r s : Nat) (a b u : Bool) (k : Nat) :=
  if u then empty r s a b k else alert a b=true
def hit (r s : Nat) (a b u : Bool) (t : Nat) :=
  ∃k,t=anchor k ∧ due r s u k ∧ status r s a b u k

variable {x : Row} {r s k t : Nat} {a b u : Bool}

private theorem prior (h : k<done r s) : (script r s k).next 0≠3 := by
  rw [script,localGate,if_pos h,gate]
  split
  · decide
  split
  · change (0:Value)≠3;decide
  split
  · decide
  split
  · decide
  split
  · decide
  unfold Veto.done trial at *;omega

private theorem which (u : Bool) (n : Nat)
    (g : (cycle n).control.next 0=(target u).next 0)
    (h : (cycle n).control.next 2=(target u).next 2) : n%5=u.toNat := by
  have e : cycle n=cycle (n%5) := by simp [cycle,tail]
  rw [e] at g h
  have y : ∀v : Bool,∀z : Fin 5,
      (cycle z.val).control.next 0=(target v).next 0 →
      (cycle z.val).control.next 2=(target v).next 2 → z.val=v.toNat := by
    decide +kernel
  exact y u ⟨n%5,by omega⟩ g h

theorem scheduled (h : (script r s k).next=(target u).next) : due r s u k := by
  have l : done r s≤k := by
    apply Nat.le_of_not_gt
    intro w
    exact prior w ((congrFun h 0).trans ((by decide : ∀v : Bool,(target v).next 0=3) u))
  rw [script,localGate,if_neg (by omega)] at h
  exact ⟨l,which u _ (congrFun h 0) (congrFun h 2)⟩

theorem assigned (h : due r s u k) : script r s k=target u := by
  rw [script,localGate,if_neg (Nat.not_lt_of_ge h.1),cycle,h.2]
  cases u <;> rfl

theorem isolated (r s : Nat) (u : Bool) : Scope.singled (target u) (script r s) :=
  fun _ e => assigned (scheduled e)

theorem tag (r s : Nat) (u : Bool) (k : Nat) : script r s k=target u ↔ due r s u k :=
  ⟨fun h => scheduled (congrArg Radix.Control.next h),assigned⟩

theorem relevant (a b : Bool) (g : due r s u k) :
    register r s a b k=4 ↔ status r s a b u k := by
  cases u
  · exact active _ _ _ _ g
  exact stopped _ _ _ _ g

theorem selected (r s : Nat) (a b u : Bool) (k : Nat) :
    register r s a b k=4 ∧ script r s k=target u ↔ due r s u k ∧ status r s a b u k :=
  ⟨fun ⟨h,z⟩ => ⟨(tag _ _ _ _).mp z,(relevant _ _ ((tag _ _ _ _).mp z)).mp h⟩,
   fun ⟨d,v⟩ => ⟨(relevant _ _ d).mpr v,assigned d⟩⟩

theorem Loaded.turn (g : Loaded x r s a b) (k : Nat) :
    Ready (Home.orbit x k) (script r s) k (register r s a b k) := by
  have h := Radix.Station.Ready.after g k
  rw [stateAt,Nat.zero_add] at h
  exact h

theorem Loaded.pin (g : Loaded x r s a b) (k : Nat) :
    Stock.pin x k=head (after (beginAt r s a b) k) := by
  rw [Stock.pin,run_add,←(trace _ _ _ _ _).1]
  exact (localGate r s k).pin (g.turn k).round

theorem Loaded.spatial (g : Loaded x r s a b) (u : Bool) (t : Nat) :
    (alarm u).fires (run x t) ↔ hit r s a b u t := by
  simp only [alarm,Scope.spatial_iff g (isolated r s u),Nat.zero_add,stateAt,selected,hit]

theorem Loaded.temporal (g : Loaded x r s a b) (u : Bool) (t : Nat) :
    heard u x t ↔ hit r s a b u t := by
  simp only [heard,Scope.temporal_iff g (isolated r s u),Nat.zero_add,stateAt,selected,hit]

theorem Loaded.stop (g : Loaded x r s a b) (h : (alarm true).fires (run x t)) :
    ∃k,t=anchor k ∧ empty r s a b k := by
  obtain ⟨k,rfl,_,w⟩ := (g.spatial _ _).mp h
  exact ⟨k,rfl,w⟩

theorem Loaded.due (g : Loaded x r s a b) (e : empty r s a b k) :
    ∃t,anchor k≤t ∧ t≤anchor (k+4) ∧ (alarm true).fires (run x t) := by
  have z := ((exactEmpty _ _ _ _ _).mp e).2
  let m := done r s+1+5*((k+3-done r s)/5)
  have u : k≤m ∧ m≤k+4 ∧ Twin.due r s true m := by
    unfold m Twin.due;change _ ∧ _ ∧ _ ∧ _=1;omega
  exact ⟨anchor m,by unfold anchor period;omega,by unfold anchor period;omega,
    (g.spatial _ _).mpr ⟨m,rfl,u.2.2,remains e u.1⟩⟩

end Rule30.TagRelay.Veto.Twin
