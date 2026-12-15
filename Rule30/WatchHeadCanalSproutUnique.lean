import Rule30.WatchHeadCanalSproutSimulation

/-! The rightmost 1 records elapsed time. Equality of any two
rows then forces equality of all three independent input pins. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Sprout

variable (n : Nat)

private theorem marker (a b c : Bool) :
    Rightmost (place n a b c) (fun _ => false) (root n+↑(53:Nat)) := by
  constructor
  · rw [upper]
    change (bits a b c).testBit 53≠false
    cases a <;> cases b <;> cases c <;> decide +kernel
  intro i hi
  obtain ⟨v,rfl⟩ : ∃ v : Nat,i=root n+↑v := ⟨(i-root n).toNat,by omega⟩
  rw [upper]
  have h : bits a b c<2^54 := by cases a <;> cases b <;> cases c <;> decide +kernel
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (by omega)))

private theorem vanish (t : Nat) : run (fun _ => false) t=fun _ => false := by
  induction t with
  | zero => rfl
  | succ t ih => rw [run,ih];rfl

theorem unique {a b c d e f : Bool} {t u : Nat}
    (q : run (place n a b c) t=run (place n d e f) u) :
    t=u ∧ a=d ∧ b=e ∧ c=f := by
  have h := marker n a b c
  have g := marker n d e f
  have l := h.after t
  have k := g.after u
  rw [vanish,q] at l
  rw [vanish] at k
  have := l.unique k
  have w : t=u := by omega
  subst u
  have p : place n a b c=place n d e f := by
    apply Classical.byContradiction
    intro r
    exact run_ne_of_bounded (r:=root n+↑(53:Nat)) r
      (fun i m => (h.2 i m).trans (g.2 i m).symm) t q
  have j (x y z : Bool) :
      place n x y z (root n+↑(42:Nat))=x ∧
      place n x y z (root n+↑(35:Nat))=y ∧
      place n x y z (root n+↑(30:Nat))=z := by
    have o := literals n x y z
    rw [←o.1,←o.2.1,←o.2.2.1]
    exact o.2.2.2
  have r := j a b c
  rw [p] at r
  have s := j d e f
  exact ⟨rfl,r.1.symm.trans s.1,r.2.1.symm.trans s.2.1,r.2.2.symm.trans s.2.2⟩

theorem functional {s q : CTS.Config prog} {x : Row}
    (h : (simulation n).Rel s x) (g : (simulation n).Rel q x) : s=q := by
  obtain ⟨a,b,c,k,_,rfl,rfl,_⟩ := h
  obtain ⟨d,e,f,m,_,rfl,v,_⟩ := g
  obtain ⟨j,rfl,rfl,rfl⟩ := unique n v
  have p : k=m := by
    rcases Nat.lt_trichotomy k m with l|l|l
    · have := increasing a b c l;omega
    · exact l
    have := increasing a b c l;omega
  rw [p]

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Sprout
