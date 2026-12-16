import Rule30.DoubleRelayDuetSlot

/-!
At each round boundary the old pair is exposed at −310,−309.
Sixteen ticks later the new pair is exposed at −320,−319. A
replacement at either boundary may discard the entire strict
east of its guard, and still launches a genuine next round.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Admission.Fresh.KillPin.Duet
set_option Elab.async false

def oldRow (s : Supply) (x : Row) (k : Nat) := run x (7807*finished s k+673)
def newRow (s : Supply) (x : Row) (k : Nat) := run x (7807*finished s k+689)
def Return (s : Supply) (f : Renew.Route) (k a : Nat) (x : Row) (z : Bits) :=
  Job.Packet (run x (884-a)) (rest s f k) (send entry (f z))
def write (x : Row) (j : Int) (z : Bits) : Row :=
  fun i => if i=j then z.1 else if i=j+1 then z.2 else x i

variable {s : Supply} {f : Renew.Route} {k a : Nat} {x y : Row} {z w : Bits}

theorem Return.report (r : Return s f k a x z) (l : a≤884) :
    Flash.Seen 27 (run x (1339-a)) (send entry (f z)) := by
  have u := Job.Packet.flash r
  rwa [←run_add,show 884-a+455=1339-a by omega] at u

theorem Return.restart (r : Return s f k a x z) (l : a≤884) :
    Slot s f (k+1) 0 (f z) (run x (7807-a)) := by
  have u := Job.Packet.returned r
  rw [←run_add,show 884-a+6923=7807-a by omega] at u
  exact ⟨missed f z,u⟩

theorem Return.future (r : Return s f k a x z) (l : a≤884) (e : f z=some w) (n : Nat) :
    Slot s f (k+1+n) 0 (Renew.spin f w n) (run x (7807-a+stepTime s*n)) := by
  have u := r.restart l
  rw [e] at u
  rw [run_add]
  exact u.future n

theorem Open.send (u : Open x ((stage f).lower (rest s f k))) :
    Return s f k 673 x (pair x) := by
  have v := Pass.computed u
  change Job.Packet _ _ (KillPin.send entry (f (previous (Duet.update (pair x))))) at v
  rw [(reverse _).1] at v
  exact v

theorem Written.returned (u : Written x ((stage f).after (rest s f k))) :
    Return s f k 689 x (previous (digits x)) := Pass.restore u

theorem oldCut (s : Supply) (e : Renew.spin f z k=some w) :
    let x := oldRow s (row s f z) k
    Open x ((stage f).lower (rest s f k)) ∧ pair x=w := by
  have t := startSlot s f z k (last s) (by have := lastCount s;omega)
  obtain ⟨u,v⟩ := t.opened
  rw [slot,lastIndex,←run_add] at u v
  rw [e] at v
  exact ⟨u,v⟩

theorem later (s : Supply) (x : Row) (k : Nat) : run (oldRow s x k) 16=newRow s x k := by
  rw [oldRow,←run_add,Nat.add_assoc];rfl

theorem newCut (s : Supply) (e : Renew.spin f z k=some w) :
    let x := newRow s (row s f z) k
    Written x ((stage f).after (rest s f k)) ∧ digits x=update w := by
  obtain ⟨u,v⟩ := oldCut s e
  have t := u.update
  rwa [v,later] at t

theorem consumed (s : Supply) (e : Renew.spin f z k=some w) :
    let x := row s f z
    let b := oldRow s x k
    let c := newRow s x k
    let v := Ring.writes s x k
    pair b=v ∧ b (-308)=true ∧ digits c=update v ∧ c (-318)=true ∧
      Return s f k 689 c v := by
  obtain ⟨l,u⟩ := oldCut s e
  obtain ⟨a,d⟩ := newCut s e
  have r := a.returned
  rw [d,(reverse _).1] at r
  dsimp only
  rw [generated s e]
  exact ⟨u,l.2,d,a.2,r⟩

theorem changed (x : Row) (j i : Int) (z : Bits) :
    write x j z i≠x i ↔ (i=j ∧ z.1≠x j) ∨ (i=j+1 ∧ z.2≠x (j+1)) := by
  by_cases a : i=j
  · subst i;simp [write,show j≠j+1 by omega,show j+1≠j by omega]
  by_cases b : i=j+1
  · subst i;simp [write,show j≠j+1 by omega,show j+1≠j by omega]
  simp [write,a,b]

theorem Open.replace (u : Open x ((stage f).lower (rest s f k))) (w : Bits) :
    let r := write x (-310) w
    digits (run r 16)=Duet.update w ∧ Return s f k 673 r w := by
  have a := u.other (r:=write x (-310) w)
    (by intro j l;rw [write,if_neg (by omega),if_neg (by omega)])
    (by rw [write,if_neg (by omega),if_neg (by omega)];exact u.2)
  have v := a.update.2
  have b := a.send
  have c : pair (write x (-310) w)=w := by simp [pair,write]
  rw [c] at v b
  exact ⟨v,b⟩

theorem Written.replace (u : Written x ((stage f).after (rest s f k))) (w : Bits) :
    Return s f k 689 (write x (-320) w) (previous w) := by
  have a := u.other (r:=write x (-320) w)
    (by intro j l;rw [write,if_neg (by omega),if_neg (by omega)])
    (by rw [write,if_neg (by omega),if_neg (by omega)];exact u.2)
  have h := a.returned
  rw [show digits (write x (-320) w)=w by simp [digits,write]] at h
  exact h

theorem replaceBoth (s : Supply) (e : Renew.spin f z k=some w) (v : Bits) :
    let x := row s f z
    let a := write (oldRow s x k) (-310) v
    let b := write (newRow s x k) (-320) (update v)
    digits (run a 16)=update v ∧ Return s f k 673 a v ∧ Return s f k 689 b v := by
  have t := (oldCut s e).1.replace v
  have u := (newCut s e).1.replace (update v)
  rw [(reverse _).1] at u
  exact ⟨t.1,t.2,u⟩

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Admission.Fresh.KillPin.Duet
