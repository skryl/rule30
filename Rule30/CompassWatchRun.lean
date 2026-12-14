import Rule30.CompassWatch

/-!
The station can keep scanning or return to plain travel. In the
latter case every later tick is silent, even though the right
word and its stored answers continue to evolve.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Port.Wake.Write
open Ruler

variable {x : Row} {i n w t : Nat} {p : Program}

theorem At.band (h : At p w i x) : Band (epoch x i) := by
  obtain ⟨⟨_,u⟩,_⟩ := h
  exact u.band

theorem At.detector (h : At p w i x) (u : Band (epoch x (i+1))) (lt : t<2634) :
    Write.detector.fires (run x (2634*i+t)) ↔ t=953 ∧ answer p (startWord w) i=true := by
  obtain ⟨⟨_,a⟩,s⟩ := h
  rw [epoch_next] at u
  rw [run_add,fires]
  change Mark (run (epoch x i) t) ∧ run (epoch x i) t 296=true ↔ _
  rw [timing a.mark u lt]
  by_cases e : t=953
  · rw [e,a.saved s,answer]
  simp [e]

theorem reportsInfinite (p : Program) (w t : Nat) :
    detector.fires (run (start (tape p 0) w) t) ↔
      ∃ i, t=2634*i+953 ∧ answer p (startWord w) i=true := by
  constructor
  · intro h
    let i := t/2634
    have e : t=2634*i+t%2634 := by unfold i;omega
    rw [e] at h
    have v := ((infinite p w i).detector (infinite p w (i+1)).band
      (show t%2634<2634 by omega)).mp h
    exact ⟨i,by omega,v.2⟩
  rintro ⟨i,rfl,q⟩
  exact ((infinite p w i).detector (infinite p w (i+1)).band (by decide)).mpr ⟨rfl,q⟩

def End (x : Row) := Ready 1 Schedule.bare x

theorem End.plain (h : End x) (j : Int) (lo : j<0) : x j=stock 0 j := by
  have e := h.2 (-1-j).toNat
  rwa [Schedule.bare,show (-1:Int)-↑(-1-j).toNat=j by omega] at e

theorem End.band (h : End x) : Band x :=
  Write.band (fun j _ hi => h.plain j (by omega))

theorem End.early (h : End x) (t : Nat) (j : Int) (lo : j<0) :
    run x t j=stock t (j-t) := by
  have a : Lane .right (Compass.full false x) 0 197 := h.1.noKick
  have v : Compass.full false x=x := by
    funext k
    rw [Compass.full]
    split
    · rw [h.plain k (by omega)]
      simp
    rfl
  rw [v] at a
  have e := a.margin (t/10+1) t (by omega) (j-t) (by omega)
  rwa [frame,Int.sub_add_cancel,Nat.zero_add] at e

theorem End.quiet (h : End x) (t : Nat) : ¬detector.fires (run x t) := by
  intro q
  have v := (fires.mp q).1
  have a := v 1 (by decide)
  have b := v 102 (by decide)
  rw [h.early _ _ (by decide),stock] at a b
  have neq : signature.testBit 1≠signature.testBit 102 := by decide +kernel
  apply neq
  rw [←a,←b]
  apply bit.same
  omega

def row (p : Program) (n w : Nat) := start (build p Schedule.bare 0 n) w

theorem ending (p : Program) (n w : Nat) : End (epoch (row p n w) n) := by
  have h := (runFinite p Schedule.bare n w n (Nat.le_refl _)).1
  rw [Nat.sub_self,build] at h
  exact h

theorem nextBand (p : Program) (n w : Nat) (lo : i≤n) : Band (epoch (row p n w) i) := by
  by_cases e : i=n
  · subst i
    exact (ending _ _ _).band
  exact (finite p Schedule.bare w (by omega : i<n)).band

theorem reportsFinite (p : Program) (n w t : Nat) :
    detector.fires (run (row p n w) t) ↔
      ∃ i<n, t=2634*i+953 ∧ answer p (startWord w) i=true := by
  constructor
  · intro h
    by_cases late : 2634*n≤t
    · apply ((ending p n w).quiet (t-2634*n)).elim
      rw [epoch,← run_add,Nat.add_sub_of_le late]
      exact h
    let i := t/2634
    have e : t=2634*i+t%2634 := by unfold i;omega
    rw [e] at h
    have lt : i<n := by unfold i;omega
    have z := ((finite p Schedule.bare w lt).detector
      (nextBand p n w (show i+1≤n by omega)) (show t%2634<2634 by omega)).mp h
    exact ⟨i,lt,by omega,z.2⟩
  rintro ⟨i,lt,rfl,q⟩
  exact ((finite p Schedule.bare w lt).detector (nextBand p n w lt) (by decide)).mpr ⟨rfl,q⟩

end Rule30.Rotor.Front.Pair.Compass.Port.Wake.Write
