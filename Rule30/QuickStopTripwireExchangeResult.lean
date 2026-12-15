import Rule30.QuickStopTripwireExchangePath
import Rule30.QuickStopTripwireExchangeBeat

/-! On the unmodified run the moving data emit the first four-cell
packet in an admissible slot. Other values at the same three data
sites, or exchanging only the packet, change the date of release. -/
namespace Rule30.Quick.Stop.Free.Tripwire.Exchange

set_option maxRecDepth 23000

variable (w : Data) (b : Bool)

private theorem matched (i : Nat) (l : i≤616) :
    run (base w) i 28=run (base key) i 28 ∧
    (i<616 → ¬Pulse.Packet (run (base w) i)) :=
  tracked (board (dataCheck w).1).starts.1 (board (dataCheck key).1).starts.1
    (upper _) (upper _) (dataCheck w).2.1 (dataCheck key).2.1 (dataTrack w) l

theorem absent (i : Nat) (l : i<770) : ¬Pulse.Packet (path w b i) := by
  by_cases h : i<154
  · rw [left _ _ _ h]
    have a := (board baseCheck.1).starts.1
    exact (tracked a a (upper _) (upper _) baseCheck.2.1 baseCheck.2.1 seedTrack
      (t:=i) (by omega)).2 h
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt h)
  rw [middle _ _ _ (by omega)]
  exact (matched w k (by omega)).2 (by omega)

theorem same (i : Nat) (l : i≤770) (r : Int) (p : r≤28) :
    path w b i r=run machine i r := by
  by_cases h : i<154
  · rw [left _ _ _ h]
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt h)
  have e : path w b (154+k) r=run (base w) k r := by
    by_cases v : k<616
    · rw [middle _ _ _ v]
    have q : k=616 := by omega
    rw [q,show 154+616=770+0 by decide,right]
    change launch w b r=_
    rw [pin,if_neg (by omega),if_neg (by omega),if_neg (by omega)]
  rw [e,run_add,←unchanged]
  refine shared ?_ (fun t v => (matched w _ (by omega)).1) _ p
  intro j m
  rw [assignment,assignment,if_neg (by omega),if_neg (by omega),if_neg (by omega),
    if_neg (by omega),if_neg (by omega),if_neg (by omega)]

theorem shows : Pulse.Packet (launch w b) ↔ b=true := by
  have h := congrArg (fun z : Nat => z.testBit 27) (gateCheck w b).1
  dsimp only at h
  rw [Nat.testBit_mod_two_pow,decide_eq_true (by decide),Bool.true_and] at h
  have e : launch w b 28=false := (upper _ 27).trans (h.trans (by cases b <;> decide))
  rw [Pulse.Packet,e,pin,pin,pin]
  change (false=false ∧ b=true ∧ (!b)=false ∧ b=true) ↔ b=true
  cases b <;> decide

theorem received : Pulse.Packet (run (base w) 616) ↔ early w=true := by
  rw [←direct,shows]

theorem guard :
    Board (launch w false) ∧ (∀i<3,stop (launch w false) i=false) ∧
    Pulse.Receives (launch w false) (launch w true) ∧
    Pulse.Response (run (launch w true)) 0 := by
  have a : Board (launch w false) := board (gateCheck w false).1
  have d : ∀i<3,stop (launch w false) i=false := (tail w false).1
  have g : Pulse.Receives (launch w false) (launch w true) := by
    refine ⟨fun i l => ?_,(shows w true).mpr rfl⟩
    rw [pin,pin,if_neg (by omega),if_neg (by omega),if_neg (by omega),
      if_neg (by omega),if_neg (by omega),if_neg (by omega)]
  have m := (Pulse.available a (i:=0) d).2 _ g
  have p : Pulse.patch (launch w false) 0 (launch w true)=run (launch w true) := by
    funext t
    rw [Pulse.patch,if_neg (by omega),Nat.sub_zero]
  rw [p] at m
  exact ⟨a,d,g,m⟩

theorem selected :
    (Pulse.Packet (path w (early w) 770) ↔ w.2.1=false ∧ w.2.2=false) ∧
    ending (path w (early w)) (date (early w)) ∧
    Pulse.Clock (path w (early w)) (bell (early w)) ∧
    (Pulse.Packet (path w b 770) ↔ b=true) ∧
    ending (path w b) (date b) ∧ Pulse.Clock (path w b) (bell b) := by
  refine ⟨?_,finalWrite _ _,trace _ _,?_,finalWrite _ _,trace _ _⟩
  · rw [show 770=770+0 by decide,right]
    change Pulse.Packet (launch w (early w)) ↔ _
    rw [shows,early,Bool.not_eq_true',Bool.or_eq_false_iff]
  rw [show 770=770+0 by decide,right]
  exact shows _ _

theorem actual :
    (run machine 154 224,run machine 154 220,run machine 154 219)=key ∧
    (∀i<770,¬Pulse.Packet (run machine i)) ∧ Pulse.Packet (run machine 770) ∧
    (∀j<36,lap (run machine) j) ∧ ending (run machine) 792 ∧
    Pulse.Clock (run machine) 846 := by
  refine ⟨data,?_⟩
  rw [←natural]
  exact ⟨absent _ _,((selected key true).2.2.2.1).mpr rfl,
    fun j l => writing _ _ _ (by change _<792;omega),finalWrite _ _,trace _ _⟩

end Rule30.Quick.Stop.Free.Tripwire.Exchange
