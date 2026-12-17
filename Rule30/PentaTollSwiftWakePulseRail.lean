import Rule30.PentaTollSwiftWakePulseMemory

/-!
Each doubled column has a permanent zero on its left.
After at most one half-period and a tick, its right neighbor
is permanently high. Thus the old value is still present with
opposite polarity two columns east when this column updates.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Bell.Pulse
open Carrier ZeroReturn Ring
set_option Elab.async false
set_option maxHeartbeats 1800000

variable {x : Row} {c : State} (b : Bank x c) {i t : Nat}

noncomputable def ready (i : Nat) := (b.cell i).tick+gap i+1

theorem held (l : (b.cell i).tick≤t) : Held (ray x t) (b.cell i).site := by
  intro u
  rw [←Carrier.add]
  exact (b.exact i).1.1 _ (by omega)

theorem pulse (l : (b.cell i).tick≤t) (a : b.drive i t=true) :
    Arrives (ray x t) (b.cell i).site := ⟨held b l,a⟩

theorem rail (l : ready b i≤t) : ray x t ((b.cell i).site+1)=true := by
  let j := (b.cell i).site
  unfold ready at l
  have one (u : Nat) (h : (b.cell i).tick≤u) :
      ray x (u+1) (j+1)=(b.read i u || ray x u (j+1)) := by
    have a : ray x u (j-1)=false := (b.exact i).1.1 _ h
    rw [advance,show j+1-2=j-1 by omega,Int.add_sub_cancel,a]
    simp [localRule,Bank.read,j]
  have onAt (u : Nat) (a : (b.cell i).tick≤u) (v : u<t) (e : b.read i u=true) :
      ray x t (j+1)=true := by
    have later (n : Nat) : ray x (u+1+n) (j+1)=true := by
      induction n with
      | zero => rw [Nat.add_zero,one _ a,e,Bool.true_or]
      | succ n ih => rw [←Nat.add_assoc,one _ (by omega),ih,Bool.or_true]
    simpa [show u+1+(t-(u+1))=t by omega] using later (t-(u+1))
  let u := t-(gap i+1)
  have h : (b.cell i).tick≤u := by unfold u;omega
  by_cases e : b.read i u=true
  · exact onAt u h (by unfold u;omega) e
  have r : b.read i (u+gap i)=(!b.read i u) := b.flip i u h
  exact onAt _ (by omega) (by unfold u;omega) (r.trans (by simp [Bool.eq_false_iff.mpr e]))

theorem copy (l : ready b i≤t) : ray x (t+1) ((b.cell i).site+2)=(!b.read i t) := by
  let j := (b.cell i).site
  change ray x (t+1) (j+2)=_
  rw [advance,show j+2-1=j+1 by omega,Int.add_sub_cancel,rail b l]
  simp [localRule,Bank.read,j]

theorem clockOrder {k : Nat} (p : i<k) : ready b i≤ready b k := by
  have a := (b.ordered p).2.2
  have h := Nat.pow_le_pow_right (show (2:Nat)>0 by decide) (Nat.le_of_lt p)
  unfold ready gap
  omega

theorem fire (l : (b.cell i).tick≤t) :
    ∃ u,t≤u ∧ u<t+gap i ∧ b.drive i u=true := by
  apply Classical.byContradiction
  intro bad
  have same (m : Nat) (p : m≤gap i) : b.read i (t+m)=b.read i t := by
    induction m with
    | zero => rfl
    | succ m ih =>
      have e : b.drive i (t+m)=false :=
        Bool.eq_false_iff.mpr (fun a => bad ⟨_,by omega,by omega,a⟩)
      rw [←Nat.add_assoc,b.update _ _ (by omega),e,Bool.false_xor,ih (by omega)]
  have z := same (gap i) (by omega)
  rw [gap,b.flip _ _ l] at z
  simp at z

theorem both (l : (b.cell i).tick≤t) (v : Bool) :
    ∃ u,t≤u ∧ u<t+gap (i+1) ∧ b.drive i u=true ∧ b.read i u=v := by
  obtain ⟨r,a,d,z⟩ := fire b l
  rw [double]
  by_cases h : b.read i r=v
  · exact ⟨r,a,by omega,z,h⟩
  refine ⟨r+gap i,by omega,by omega,(b.same _ _ (by omega)).trans z,?_⟩
  rw [gap,b.flip _ _ (by omega)]
  exact (show ∀ a b : Bool,a≠b → (!a)=b by decide) _ _ h

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Bell.Pulse
