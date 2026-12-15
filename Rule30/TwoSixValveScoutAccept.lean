import Rule30.TwoSixValveScoutRun

/-!
Calibration may make a request arbitrarily late. The first
acceptance after any such delay still preserves every older
symbol and stores the requested letter with a new sentinel.
-/
namespace Rule30.Two.Six.Valve.Scout
open Ray.Field (Board Calibrated)
open Log (Holds address)
open Pipe (Armed Port)

variable {s : Board} {r : Arithmetic.Tape} {o a b d i t : Nat} {w : List Nat}

theorem least {x : Nat → Bool} (h : ∃ j, x j=true) :
    ∃ t, x t=true ∧ ∀ k<t, x k=false := by
  obtain ⟨j,g⟩ := h
  obtain ⟨_,l,z⟩ := Odometer.first_spec x j
  refine ⟨_,?_,l⟩
  cases e : x (Odometer.first x j) with
  | true => rfl
  | false => exact e.symm.trans (by rw [z e,g])

theorem eventual (h : Armed s r o w a) (d b : Nat) :
    ∃ t, Pipe.First s r (address o w.length) d b t := by
  let i := address o w.length
  let z := a+2^i*b
  let k := Log.rounds (s.after z) i d
  let u := z+2^i*k
  have m : b≤z := Nat.le_trans (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))
    (Nat.le_add_left _ _)
  have f : b≤u := Nat.le_trans m (Nat.le_add_right _ _)
  apply least
  refine ⟨u-b+i,?_⟩
  rw [Pipe.trial h.pos,Nat.add_sub_of_le f,Pipe.agree_iff h.good]
  constructor
  · intro j t
    unfold u
    rw [←Log.after_add]
    exact (Log.responses (h.good.after _) _ _).2 _ t
  unfold u z
  rw [Nat.add_assoc,←Nat.mul_add]
  exact Pipe.stable h.good h.lock (Nat.dvd_mul_right _ _)

theorem append (h : Armed s r o w a) (l : d<7) (y : a≤t)
    (g : Pipe.agree (address o w.length) d (Pipe.input s t)=true)
    (p : Pipe.Locked s r (address o w.length) t) : Holds (s.after t) o (w++[d]) := by
  have keep (j : Nat) (f : j<address o w.length) :
      (s.after t).read j=(s.after a).read j := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le y
    obtain ⟨m,rfl⟩ := (Pipe.aligned h.good h.lock k).mp p
    rw [←Log.after_add]
    exact Log.keep h.tape.good f _
  have f := (Pipe.agree_iff h.good _ _ _).mp g
  have same (j : Nat) (e : j<6) :
      (s.after t).read (address o w.length+j)=
      (Log.write (s.after a) o d).read (address o w.length+j) := by
    rw [f _ e,Log.write,Log.delay,h.tape.limit]
    exact ((Log.responses h.tape.good _ _).2 j e).symm
  have all (j : Nat) (e : j<address o w.length+6) :
      (s.after t).read j=(Log.write (s.after a) o d).read j := by
    by_cases b : j<address o w.length
    · rw [keep j b,h.tape.kept d b]
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt b)
    exact same _ (by omega)
  have cell (j : Nat) (e : j≤(w++[d]).length) :
      Log.cell (s.after t) o j=Log.cell (Log.write (s.after a) o d) o j := by
    simp only [List.length_append,List.length_singleton] at e
    rw [Log.cell,Log.cell,all _ (by unfold address;omega),
      all (address o j+1) (by unfold address;omega),all (address o j+2) (by unfold address;omega)]
  have u := h.tape.write l
  exact ⟨h.good.after _,u.symbols,fun j x => (cell j (by omega)).trans (u.word _ x),
    (cell _ (Nat.le_refl _)).trans u.endAt⟩

theorem accepted (h : Armed s r o w a) (l : d<7) (y : a≤b)
    (g : Pipe.First s r (address o w.length) d b t) :
    ∃ z, b≤z ∧ b+t=z+address o w.length ∧
      Pipe.Locked s r (address o w.length) z ∧ Holds (s.after z) o (w++[d]) := by
  have e : address o w.length≤t := by
    by_cases f : t<address o w.length
    · exact False.elim (Bool.noConfusion (g.1.symm.trans (Pipe.cold f)))
    omega
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le e
  have x := g.1
  rw [Nat.add_comm] at x
  obtain ⟨v,p⟩ := (Pipe.trial h.pos k).mp x
  exact ⟨b+k,by omega,by omega,p,append h l (by omega) v p⟩

end Rule30.Two.Six.Valve.Scout
