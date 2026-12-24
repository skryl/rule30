import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortRelease

/-! Every new or repeated record reaches the tracked
comparison ray. The checker tests whether this ray kept
its value, without comparing stored numerical depths. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port

def Contact (z : Row) (n t : Nat) (r : Int) :=
  ∃s : Nat,Track z s r ∧ Resume z s n ∧ Meet (entry z n) t r

def Held (z : Row) (n : Nat) :=
  ∃t r,Contact z n t r ∧ output (entry z n) t r=wire (entry z n) t r

variable {z : Row} {s n t d e : Nat} {r : Int} (h : Controller z) (f : Ends z)
include h f

theorem available (b : Top z (n-1) d) (m : Mark (entry z n) e) (g : d≤e)
    (l : 0<s) (u : s<n) : Free z s n := by
  by_cases q : Free z s n
  · exact q
  obtain ⟨i,p⟩ := existsMark f l
  have a := b.largest s i l (by omega) p
  obtain ⟨j,c,v⟩ := skipped h p u q
  have w := distinct m v
  omega

theorem contact :
    Contact z n t r ↔ ∃d e : Nat,Top z (n-1) d ∧ Mark (entry z n) e ∧
      d≤e ∧ t=lag d ∧ r=atDepth d := by
  constructor
  · rintro ⟨s,p,a,g⟩
    have l := a.1
    obtain ⟨d,rfl,b⟩ := top h f p
    obtain ⟨e,v⟩ := existsMark f (by omega : 0<n)
    obtain ⟨u,w⟩ := (eligible (returnAt h _) v).mp g
    exact ⟨_,_,extend h f b (by omega) (prior a),v,w,u,rfl⟩
  rintro ⟨d,e,b,m,a,rfl,rfl⟩
  obtain ⟨i,u,v,_⟩ := b.found
  obtain ⟨s,r,l,w,p,q⟩ := cover h f (n-1) (by omega)
  obtain ⟨j,rfl,c⟩ := top h f p
  have g := Serial.unique (extend h f c w q) b
  subst j
  obtain ⟨_,x,_⟩ := launches h f l
  exact ⟨s,p,resume x (by omega) q (available h f b m a l (by omega)),
    (eligible (returnAt h _) m).mpr ⟨rfl,a⟩⟩

theorem recordRead (b : Top z (n-1) d) (m : Mark (entry z n) e) (g : d≤e) :
    Contact z n (lag d) (atDepth d) ∧
    output (entry z n) (lag d) (atDepth d)=
      (wire (entry z n) (lag d) (atDepth d) ^^ decide (d<e)) := by
  obtain ⟨_,_,_,a⟩ := b.found
  exact ⟨(contact h f).mpr ⟨d,e,b,m,g,rfl,rfl⟩,
    (read (returnAt h _) m a.pos ((eligible (returnAt h _) m).mpr ⟨rfl,g⟩)).2.2⟩

theorem alarm (n : Nat) : Held z n ↔ Alarm z n := by
  rw [detected h f]
  constructor
  · rintro ⟨t,r,p,q⟩
    obtain ⟨d,e,b,m,g,rfl,rfl⟩ := (contact h f).mp p
    rw [(recordRead h f b m g).2] at q
    by_cases a : d<e
    · rw [decide_eq_true a] at q
      cases w : wire (entry z n) (lag d) (atDepth d) <;> rw [w] at q <;> contradiction
    have l : e=d := by omega
    subst e
    exact ⟨_,b,m⟩
  rintro ⟨d,b,m⟩
  obtain ⟨p,g⟩ := recordRead h f b m (Nat.le_refl _)
  exact ⟨_,_,p,by simpa using g⟩

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port
