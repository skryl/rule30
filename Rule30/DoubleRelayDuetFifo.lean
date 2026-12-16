import Rule30.DoubleRelayDuetEdit

/-!
After both writes the older word is recovered at the same sites
for all four interventions. Each value survives every older symbol
and is consumed again at a matching guarded arithmetic boundary.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Admission.Fresh.KillPin.Duet
set_option Elab.async false

def sample (x : Row) (j : Nat) := run x (7807*(j-6)+663) (-301)
def recall (s : Supply) (x : Row) : Bits :=
  (sample x (resume s.later),sample x (resume s.later+1))
def wait (s : Supply) (x : Row) := run x (7807*(last s-5)+673)
def returns (s : Supply) (f : Renew.Route) (k : Nat) (x : Row) (z : Bits) :=
  let a := wait s x
  let b := run a 16
  Open a ((stage f).lower (rest s f k)) ∧ pair a=z ∧
  Written b ((stage f).after (rest s f k)) ∧ digits b=update z ∧ Return s f k 689 b z
def olderWord (x : Row) (j : Nat) := sample x (4*j+6) ^^ sample x (4*j+6+1)

variable {s : Supply} {f : Renew.Route} {k : Nat} {x : Row} {z : Bits}

theorem Slot.sample (a : Slot s f k 5 (some z) x) (j : Nat) (l : 6≤j) (u : j<turns s.later) :
    Duet.sample x j=((wire (old s k) j).send z).1 := by
  have b := (a.to (j:=j-1) (by omega) (by omega)).early (by omega)
  have t := b.raw
  rwa [←run_add,show j-1-5=j-6 by omega,labelAt,show j-1+1=j by omega,
    send,Admission.high] at t

theorem Slot.older (a : Slot s f k 5 (some z) x) (j : Nat) (l : j<s.later.length) :
    olderWord x j=bit (old s k) j := by
  have u : j<(old s k).length := by rwa [old_length]
  rw [olderWord,a.sample _ (by omega) (by unfold turns;omega),
    a.sample _ (by omega) (by unfold turns;omega),
    across _ _ 0 u (by decide),across _ _ 1 u (by decide)]
  simp [straight,Wire.send,orient]

theorem Slot.recalled (a : Slot s f k 5 (some z) x) : recall s x=z := by
  rw [recall,a.sample _ (by unfold resume;omega) (by unfold turns resume;omega),
    a.sample _ (by unfold resume;omega) (by unfold turns resume;omega),←Fresh.begin s k,
    show wire (old s k) (resume (old s k))=straight from returnAt _ 0 (by decide),
    returnAt _ 1 (by decide)]
  simp [straight,Wire.send,back,swap]

theorem Slot.waiting (a : Slot s f k 5 (some z) x) (p : Nat) (l : p≤s.later.length) :
    let j := 4*p+6
    Renew.queue (old s k) s.later f z (p+4)=(old s k).drop p++[true,z.1,z.2] ∧
      Duet.sample x j=z.1 ∧ recall s x=z := by
  dsimp only
  rw [Renew.before _ _ _ _ _ (by omega),delayed _ _ _ _ l,a.recalled,
    a.sample _ (by omega) (by unfold turns;omega),held _ _ (by rwa [old_length])]
  simp [straight,Wire.send]

theorem Slot.retained (a : Slot s f k 5 (some z) x) : returns s f k x z := by
  have c := a.to (j:=last s) (by unfold last;omega) (by have := lastCount s;omega)
  obtain ⟨t,g⟩ := c.opened
  rw [←run_add] at t g
  rw [Option.getD_some] at g
  obtain ⟨u,d⟩ := t.update
  have h := u.returned
  rw [g] at d
  rw [d,(reverse _).1] at h
  exact ⟨t,g,u,d,h⟩

theorem Slot.fifo (a : Slot s f k 0 (some z) x) (m : Bits) :
    let y := through x m
    let v := writes x m
    v=masked z m ∧ (∀ j<s.later.length,olderWord y j=bit (old s k) j) ∧
      recall s y=v ∧ returns s f k y v := by
  obtain ⟨u,h⟩ := a.two m
  dsimp only
  rw [u]
  exact ⟨rfl,h.older,h.recalled,h.retained⟩

theorem intervened (s : Supply) {y : Bits} (e : Renew.spin f z k=some y) (wanted : Bits) :
    let x := slot s (row s f z) k 0
    let m := masked y wanted
    let t := through x m
    writes x m=wanted ∧ (∀ j<s.later.length,olderWord t j=bit (old s k) j) ∧
      recall s t=wanted ∧ returns s f k t wanted := by
  have h := startSlot s f z k 0 (positive _)
  rw [e] at h
  have g := h.fifo (masked y wanted)
  dsimp only at g
  have c : masked y (masked y wanted)=wanted := by simp [masked]
  rw [c] at g
  obtain ⟨l,m,u,v⟩ := g
  rw [l] at u v
  exact ⟨l,m,u,v⟩

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Admission.Fresh.KillPin.Duet
