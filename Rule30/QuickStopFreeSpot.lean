import Rule30.QuickStopFreeWord

/-! Three phase-free detectors. Each fires just once, one
tick before the break, at the break, or three ticks later. -/
namespace Rule30.Quick.Stop.Free

inductive Signal where
  | before | now | later
deriving DecidableEq

def Signal.bits : Signal → Nat
  | .before => 17
  | .now => 27
  | .later => 0

def Signal.delay : Signal → Nat
  | .before => 9
  | .now => 10
  | .later => 13

def Signal.alarm (s : Signal) : Detector :=
  ⟨0,List.ofFn (fun i : Fin 5 => s.bits.testBit i.val),by simp⟩

theorem Signal.desc (s : Signal) (x : Row) :
    s.alarm.fires x ↔ low (move x)%32=s.bits := by
  have e (i : Nat) (l : i<5) : (low (move x)).testBit i=x (0+↑i) := by
    rw [low_bit _ (by omega),move]
    congr 1;omega
  constructor
  · intro h
    have y : s.bits%32=s.bits := by cases s <;> decide
    rw [←y]
    apply Twenty.equal_mod (n:=5)
    intro i l
    rw [e i l]
    have a := h ⟨i,by simp [alarm,l]⟩
    simpa only [alarm,List.get_eq_getElem,List.getElem_ofFn] using a
  intro g ⟨i,l⟩
  simp [alarm] at l
  have a := congrArg (fun z : Nat => z.testBit i) g
  change (low (move x)%2^5).testBit i=_ at a
  rw [←Agree.truncate _ _ _ l,e _ l] at a
  simpa only [alarm,List.get_eq_getElem,List.getElem_ofFn] using a

private theorem avoid (s : Signal) : ∀ t : Fin 11, ∀ b : Bool,
    (known true t.val 2 → b=(trace true false 2).testBit t.val) →
    (drive false t.val).1.toNat + 2*((trace true false 0).testBit t.val).toNat +
      4*((trace true false 1).testBit t.val).toNat+8*b.toNat≠s.bits%16 := by
  cases s <;> decide +kernel

theorem Latched.no_signal {x : Row} (m : Latched x) (s : Signal) (t : Nat) :
    ¬s.alarm.fires (run x t) := by
  intro y
  let p := t%11
  have l : p<11 := by unfold p;omega
  have v := (m.aligned (t/11)).loop.2 p l
  rw [←run_add,show 11*(t/11)+p=t by unfold p;omega] at v
  have h := avoid s ⟨p,l⟩ (run x t 3) (v.2 2 (by decide))
  change (drive false p).1.toNat + 2*((trace true false 0).testBit p).toNat +
    4*((trace true false 1).testBit p).toNat+8*(run x t 3).toNat≠s.bits%16 at h
  rw [←v.1,←v.2 0 (by decide) (Or.inr (Or.inl (by decide))),
    ←v.2 1 (by decide) (Or.inr (Or.inl (by decide)))] at h
  have f (i : Nat) (l : i<5) : run x t (0+↑i)=s.bits.testBit i := by
    simpa only [Signal.alarm,List.get_eq_getElem,List.getElem_ofFn] using y ⟨i,by simp [Signal.alarm,l]⟩
  apply h
  change (run x t (0+↑(0:Nat))).toNat + 2*(run x t (0+↑(1:Nat))).toNat +
      4*(run x t (0+↑(2:Nat))).toNat+8*(run x t (0+↑(3:Nat))).toNat=s.bits%16
  rw [f _ (by decide),f _ (by decide),f _ (by decide),f _ (by decide)]
  cases s <;> decide

private theorem timingTable (s : Signal) : ∀ b : Bool, ∀ t : Fin (cycles b),
    let z := layer b t.val
    5≤z.width ∧ ∀ j : Fin z.size,
      (z.get j.val%32=s.bits ↔ b=true ∧ t.val=s.delay) := by
  cases s <;> decide +kernel

theorem Armed.timing {x : Row} (a : Armed x) (s : Signal) {t : Nat}
    (l : t<cycles (hit x)) : s.alarm.fires (run x t) ↔ hit x=true ∧ t=s.delay := by
  obtain ⟨j,m⟩ := (round a (Nat.le_of_lt l)).2
  obtain ⟨d,v⟩ := timingTable s (hit x) ⟨t,l⟩
  change 5≤(layer (hit x) t).width at d
  rw [s.desc,←Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 d),m]
  exact v j

theorem Armed.spot {x : Row} (a : Armed x) (s : Signal) (t : Nat) :
    s.alarm.fires (run x t) ↔ ∃ j,First (trial x) j ∧ t=11*j+s.delay := by
  constructor
  · intro g
    by_cases h : ∃ k,k≤t/11 ∧ trial x k=true
    · obtain ⟨k,u,v⟩ := h
      obtain ⟨j,e⟩ := earliest (p:=trial x) ⟨k,v⟩
      have l : j≤k := Nat.le_of_not_gt (fun m => Bool.false_ne_true ((e.2 k m).symm.trans v))
      by_cases w : t<11*j+33
      · have q := (a.visit e.2).timing s (t:=t-11*j)
          (by rw [show hit (run x (11*j))=true from e.1];change _<33;omega)
        rw [←run_add,show 11*j+(t-11*j)=t by omega] at q
        exact ⟨j,e,by have z := (q.mp g).2;omega⟩
      have z := (a.fired e).no_signal s (t-(11*j+33))
      rw [←run_add,show 11*j+33+(t-(11*j+33))=t by omega] at z
      exact False.elim (z g)
    have z (i : Nat) (u : i≤t/11) : trial x i=false :=
      Bool.eq_false_iff.mpr (fun v => h ⟨_,u,v⟩)
    have y := (a.visit (k:=t/11) (fun i r => z _ (by omega))).timing s (t:=t%11)
      (by unfold cycles;split <;> omega)
    rw [←run_add,show 11*(t/11)+t%11=t by omega] at y
    exact False.elim (Bool.false_ne_true ((z _ (by omega)).symm.trans (y.mp g).1))
  rintro ⟨j,e,rfl⟩
  rw [run_add]
  exact ((a.visit e.2).timing s
    (by rw [show hit (run x (11*j))=true from e.1];cases s <;> decide)).mpr ⟨e.1,rfl⟩

end Rule30.Quick.Stop.Free
