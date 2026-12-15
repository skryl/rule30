import Rule30.TagRelayPermitTag

/-! Every cyclic tag orbit fitting the canonical three slots has one
physical permit per deletion. The alarm is a fixed local event on the
same unrestricted orbit. Interventions are separate comparisons. -/
namespace Rule30.TagRelay.Permit
open HiddenTile HiddenTile.Holly HiddenTile.Holly.Home
open HiddenTile.Holly.Home.Queue (input fits Fits)
open HiddenTile.Ivy.Fifo (Word line table)

variable {p : CTS.Program} {w : Word} {x : Row} {k : Nat} {v : Bool}

theorem Loaded.vertical (h : Loaded x p w) (g : Fits p w) (t : Nat) :
    found x t ↔ ∃j,t=anchor j ∧ line p w j=[] := by
  simp only [Ready.vertical h,stateAt g,(g _).empty]

theorem Loaded.spatial (h : Loaded x p w) (g : Fits p w) (t : Nat) :
    detector.fires (run x t) ↔ ∃j,t=anchor j ∧ line p w j=[] := by
  simp only [Ready.spatial h,stateAt g,(g _).empty]

theorem Loaded.halts (h : Loaded x p w) (g : Fits p w) :
    Halts CTS.next CTS.halted (CTS.initial p w) ↔ detector.eventually x := by
  constructor
  · rintro ⟨j,b⟩
    exact ⟨anchor j,(h.spatial g _).mpr ⟨j,rfl,b⟩⟩
  rintro ⟨t,b⟩
  obtain ⟨j,_,a⟩ := (h.spatial g _).mp b
  exact ⟨j,a⟩

theorem Loaded.forever (h : Loaded x p w) (g : Fits p w) (live : ∀j,line p w j≠[])
    (t : Nat) : run x (t+period*p.size) sensor=run x t sensor := by
  apply Ready.forever h (cyclic p) _ t
  intro j
  rw [stateAt g,ne_eq,(g j).empty]
  exact live j

theorem Loaded.verticalEdit (h : Loaded x p w) (g : Fits p w) (b : Bounded p w k v) (t : Nat) :
    heard (edited x k v) t ↔ ∃j,t=anchor j ∧ diagnostic p w k v j=[] := by
  simp only [Ready.verticalEdit h,alteredAt g b,(b _).empty]

theorem Loaded.spatialEdit (h : Loaded x p w) (g : Fits p w) (b : Bounded p w k v) (t : Nat) :
    detector.fires (edited x k v t) ↔ ∃j,t=anchor j ∧ diagnostic p w k v j=[] := by
  simp only [Ready.spatialEdit h,alteredAt g b,(b _).empty]

theorem Loaded.difference (h : Loaded x p w) (g : Fits p w) (b : Bounded p w k v) (t : Nat) :
    edited x k v t sensor≠run x t sensor ↔ t%period=1291 ∧
      decide (diagnostic p w k v (t/period)≠[])≠decide (line p w (t/period)≠[]) := by
  simp only [Ready.difference h,alteredAt g b,stateAt g,ne_eq,(b _).empty,(g _).empty]

theorem Loaded.losses (h : Loaded x p w) (g : Fits p w) (b : Bounded p w k v)
    (live : ∀j,line p w j≠[]) (t : Nat) :
    edited x k v t sensor≠run x t sensor ↔ ∃j,t=mark j ∧ diagnostic p w k v j=[] := by
  rw [h.difference g b,decide_eq_true (live _)]
  simp only [ne_eq,decide_eq_true_eq,Decidable.not_not]
  constructor
  · rintro ⟨e,a⟩
    exact ⟨t/period,by unfold mark period at *;omega,a⟩
  rintro ⟨j,e,a⟩
  unfold mark period at *
  rw [show t/69537=j by omega]
  exact ⟨by omega,a⟩

/-- The existential encoder depends on the program alone. The read
and intervention coordinates are independent even of that program. -/
theorem experiment (p : CTS.Program) :
    ∃e : Encoding,Common e ∧ ∀w,
      let x := e.row w
      Loaded x p w ∧ (Fits p w →
        (Halts CTS.next CTS.halted (CTS.initial p w) ↔ detector.eventually x) ∧
        (∀t,found x t ↔ detector.fires (run x t)) ∧
        (∀t,detector.fires (run x t) ↔ ∃j,t=anchor j ∧ line p w j=[]) ∧
        ((∀j,line p w j≠[]) → ∀t,run x (t+period*p.size) sensor=run x t sensor) ∧
        ∀k,pin x k=(line p w k).head?.getD false ∧
          line p w (k+1)=issue (table p k) (line p w k) (pin x k) ∧
          (∀i,edited x k (!pin x k) (date k) i≠run x (date k) i ↔ i=3379) ∧
          ∀v,(fits (issue (table p k) (line p w k) v) →
            Ready (edited x k v (period*(k+1))) (compile p) (k+1)
              (input (issue (table p k) (line p w k) v))) ∧
            (Bounded p w k v → ∀t,
              detector.fires (edited x k v t) ↔ ∃j,t=anchor j ∧ diagnostic p w k v j=[])) := by
  obtain ⟨e,c,a⟩ := installation p
  refine ⟨e,c,fun w => ⟨a w,fun g => ?_⟩⟩
  have h := a w
  refine ⟨h.halts g,fun t => ?_,h.spatial g,h.forever g,fun k => ?_⟩
  · rw [h.vertical g,h.spatial g]
  exact ⟨(h.gate g k).1,(h.gate g k).2,one _ _,fun _ => ⟨h.force g,h.spatialEdit g⟩⟩

end Rule30.TagRelay.Permit
