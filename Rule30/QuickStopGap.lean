import Rule30.QuickStopStream
import Rule30.QuickStopSieve

/-! Once a pulse has arrived, even an arbitrary later stream with
no adjacent pulses cannot sustain a period-eleven column through
four aligned cycles. The starting time of the next check is free. -/
namespace Rule30.Quick.Stop

def Spaced (p : Stream) := ∀ k,p k=true → p (k+1)=false

private theorem classify (f : Nat → Bool)
    (e : ∀ d<11,d≠1 ∧ d≠3 ∧ d≠8 ∧ d≠10 → f d=(0x20:Nat).testBit d) :
    ∃ j,j<16 ∧ ∀ d<11,f d=Filter.pattern j d := by
  let j := (f 1).toNat+2*(f 3).toNat+4*(f 8).toNat+8*(f 10).toNat
  have z : j<16 ∧ j.testBit 0=f 1 ∧ j.testBit 1=f 3 ∧ j.testBit 2=f 8 ∧ j.testBit 3=f 10 := by
    unfold j
    generalize f 1=a;generalize f 3=b;generalize f 8=c;generalize f 10=g
    cases a <;> cases b <;> cases c <;> cases g <;> decide
  refine ⟨j,z.1,?_⟩
  intro d l
  by_cases a : d=1
  · subst d;exact z.2.1.symm
  by_cases b : d=3
  · subst d;exact z.2.2.1.symm
  by_cases c : d=8
  · subst d;exact z.2.2.2.1.symm
  by_cases g : d=10
  · subst d;exact z.2.2.2.2.symm
  rw [e d l ⟨a,b,c,g⟩,Filter.pattern]
  all_goals omega

variable {p : Stream} {x : Row} {k : Nat}

theorem Installed.gap (h : Installed p x) (sp : Spaced p) (m : memory p k=true) :
    ∃ d,d<33 ∧ run x (11*k+d) 3≠run x (11*k+d+11) 3 := by
  apply Classical.byContradiction
  intro hn
  have eq (d : Nat) (l : d<33) : run x (11*k+d) 3=run x (11*k+d+11) 3 :=
    Classical.byContradiction (fun a => hn ⟨_,l,a⟩)
  have mem (j : Nat) : memory p (k+j)=true := by
    obtain ⟨u,l,y⟩ := (stored _ _).mp m
    exact (stored _ _).mpr ⟨u,by omega,y⟩
  have same (j : Nat) (e : j<3) : p (k+j)=p (k+(j+1)) := by
    have a := eq (11*j+6) (by omega)
    rw [show 11*k+(11*j+6)+11=11*(k+(j+1))+6 by omega,
      show 11*k+(11*j+6)=11*(k+j)+6 by omega,h.decision,h.decision,mem,mem] at a
    simpa using a
  have quiet (j : Nat) (l : j≤3) : p (k+j)=false := by
    induction j with
    | zero =>
      by_cases u : p k=true
      · exact (same 0 (by omega)).trans (sp k u)
      exact Bool.eq_false_iff.mpr u
    | succ j ih => rw [←same j (by omega),ih (by omega)]
  let f := fun t : Nat => run x (11*k+t) 3
  have reduces (d : Nat) (l : d<35) : f d=f (d%11) := by
    induction d using Nat.strongRecOn with
    | ind d ih =>
      by_cases a : d<11
      · rw [Nat.mod_eq_of_lt a]
      have q : f (d-11)=f d := by
        unfold f
        rw [eq _ (by omega),show 11*k+(d-11)+11=11*k+d by omega]
      rw [←q,ih _ (by omega) (by omega),show (d-11)%11=d%11 by omega]
  have b (d : Nat) (l : d<11) (a : d≠1 ∧ d≠3 ∧ d≠8 ∧ d≠10) :
      f d=(0x20:Nat).testBit d := by
    have v := h.read k d 2 l (by decide) (Or.inr (Or.inr a))
    rw [m,show p k=false from quiet 0 (by omega)] at v
    exact v
  obtain ⟨j,l,a⟩ := classify f b
  apply Filter.impossible (x:=run x (11*k)) l
  · intro t lt
    rw [←run_add,show 11*k+t=11*(k+t/11)+t%11 by omega]
    have u := h.read (k+t/11) (t%11) 1 (by omega) (by decide) (Or.inr (Or.inl (by decide)))
    rw [mem,quiet _ (by omega)] at u
    exact u
  intro t lt
  rw [←run_add]
  exact (reduces t lt).trans (a _ (by omega))

theorem Installed.irreversible (h : Installed p x) (sp : Spaced p)
    (hit : p k=true) {t : Nat} (l : 11*k+6≤t) :
    ∃ d,d<43 ∧ run x (t+d) 3≠run x (t+d+11) 3 := by
  let j := (t+10)/11
  have a : k<j ∧ t≤11*j ∧ 11*j≤t+10 := by unfold j;omega
  obtain ⟨i,e,u⟩ := h.gap sp ((stored p j).mpr ⟨k,a.1,hit⟩)
  refine ⟨11*j+i-t,by omega,?_⟩
  rw [Nat.add_sub_of_le (by omega : t≤11*j+i)]
  exact u

end Rule30.Quick.Stop
