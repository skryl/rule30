import Rule30.PentaTollSwiftSchedule

/-! An exact target on raw boolean samples. The first |w| periods
each contain one root. Thereafter each outgoing tap has exactly
one eligible position in a disjoint interval of three slots.
There are no input-dependent switches. -/
namespace Rule30.Penta.Toll.Swift.Nine.Code
set_option Elab.async false
variable {α : Type} (c : Code α)

structure Pipe (w : List α) (incoming outgoing : Nat → Bool) : Prop where
  initial : ∀i (l : i<w.length),∀t,t<c.period →
    (incoming (c.period*i+t)=true ↔ t=c.root w[i])
  copy : ∀k t,t<3 → (incoming (c.period*w.length+3*k+t)=true ↔
    t=c.tritAt (k/3) ∧ outgoing k=true)

def target (k : Nat) := c.edge (c.address (k/3)) (k%3)

theorem fromRoot (a : α) (i : Nat) :
    c.Valid (c.period*i+c.root a) ∧ c.address (c.period*i+c.root a)=a := by
  obtain ⟨h,l⟩ := c.beginAt a
  rw [Nat.add_comm,c.sameAddress,address,if_pos h.1,l]
  exact ⟨c.sameValid h _,rfl⟩

variable {c} {w : List α} {incoming outgoing : Nat → Bool}

theorem Pipe.valid (p : c.Pipe w incoming outgoing)
    (ne : w≠[]) (active : ∀k,outgoing k=true → incoming (k/3)=true)
    (j : Nat) (hit : incoming j=true) : c.Valid j := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    by_cases e : j<c.period*w.length
    · have h : j/c.period<w.length := (Nat.div_lt_iff_lt_mul c.pos).mpr
        (by rw [Nat.mul_comm];exact e)
      have b := p.initial _ h _ (Nat.mod_lt j c.pos)
      have z := Nat.div_add_mod j c.period
      rw [z] at b
      have r := b.mp hit
      exact (show c.period*(j/c.period)+c.root w[j/c.period]=j by rw [←r,z]) ▸
        (c.fromRoot w[j/c.period] (j/c.period)).1
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt e)
    have eq : c.period*w.length+3*(n/3)+n%3=c.period*w.length+n := by omega
    have b := p.copy (n/3) (n%3) (by omega)
    rw [eq] at b
    obtain ⟨r,g⟩ := b.mp hit
    have y : c.route w.length (n/3)=c.period*w.length+n := by rw [route,←r,eq]
    have l := c.later (List.length_pos_iff.mpr ne) (n/3)
    rw [y] at l
    have v := ih _ l (active _ g)
    have d := c.deliver v (i:=(n/3)%3) (by omega) w.length
    rw [show 3*(n/3/3)+(n/3)%3=n/3 by omega,y] at d
    exact d.1

theorem Pipe.read (p : c.Pipe w incoming outgoing)
    (ne : w≠[]) (active : ∀k,outgoing k=true → incoming (k/3)=true)
    (k : Nat) (h : outgoing k=true) : c.address (c.route w.length k)=c.target k := by
  have v := p.valid ne active _ (active _ h)
  have d := c.deliver v (i:=k%3) (by omega) w.length
  rw [show 3*(k/3)+k%3=k by omega] at d
  exact d.2

end Rule30.Penta.Toll.Swift.Nine.Code
