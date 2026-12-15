import Rule30.QuickStopTripwirePulseResult

/-! The moving data produce the same four-cell word in the
unmodified execution. On the diagnostic copies the relay value
decides the presence of this word at the same tick. -/
namespace Rule30.Quick.Stop.Free.Tripwire.Pulse

def bitsAt (z : Nat) :=
  z.testBit 27=false ∧ z.testBit 28=true ∧ z.testBit 29=false ∧ z.testBit 30=true

instance (z : Nat) : Decidable (bitsAt z) := by unfold bitsAt;infer_instance

private theorem reads {x : Row} {z : Nat} (f : Full x z) : Packet x ↔ bitsAt z := by
  have a : x 28=z.testBit 27 := f 27
  have b : x 29=z.testBit 28 := f 28
  have c : x 30=z.testBit 29 := f 29
  have d : x 31=z.testBit 30 := f 30
  rw [Packet,bitsAt,a,b,c,d]

set_option maxRecDepth 23000
set_option maxHeartbeats 39000000
set_option Elab.async false

theorem arrivalCheck (w : Data) (b : Bool) :
    bitsAt (Port.forward (east (force w b) 9) 2) ↔ b=true := by
  rcases w with ⟨c,d,e⟩
  cases c <;> cases d <;> cases e <;> cases b <;> decide +kernel

theorem shows (w : Data) (b : Bool) : Packet (history w b 904) ↔ b=true := by
  have a : Board (lastCopy w b) := board (forceCheck w b).1
  obtain ⟨_,s,f⟩ := checked a.starts.1 (upper _) (Window.relayCheck w b).1
  have g := s.1.forward f (t:=2) (by decide)
  rw [row,←run_add] at g
  rw [show 904=704+200 by decide,right]
  exact (reads g).trans (arrivalCheck w b)

theorem fromWord (w : Data) : Packet (run (firstCopy w) 750) ↔ w=key := by
  have g := shows w (decide (w=key))
  rw [show 904=154+750 by decide,generated,decide_eq_true_eq] at g
  exact g

private theorem checked40 : check 40 origin=true := by decide +kernel
private theorem checked42 : check 42 origin=true := by decide +kernel

private theorem earlier :
    (∀i : Fin 11, ¬bitsAt (Port.forward (east origin 40) i.val)) ∧
    (∀i : Fin 11, ¬bitsAt (Port.forward (Port.advance (east origin 40)) i.val)) ∧
    (∀i : Fin 2, ¬bitsAt (Port.forward (roll (east origin 40)) i.val)) := by
  decide +kernel

theorem actual :
    Packet (run entry 904) ∧ (∀t<904, ¬Packet (run entry t)) ∧
    (∀i,reports entry i ↔ i=978) := by
  have h := shows key true
  rw [natural] at h
  refine ⟨h.mpr rfl,?_,result.2.2.2.2.2.2.2⟩
  have a : Board entry := board deliveredCheck.1
  have c := (checked a.starts.1 (upper _) checked42).1
  intro i l
  by_cases v : i<880
  · exact (available a (i:=i) (fun k u => c _ (by omega))).1
  have f := (checked a.starts.1 (upper _) checked40).2.2
  change Full (run entry 880) (east origin 40) at f
  obtain ⟨g,_,s⟩ := result.2.2.1 40 (by decide)
  change Displays (run entry 880) .one at g
  change Displays (run entry 891) .eleven at s
  by_cases r : i<891
  · have b := g.1.forward f (t:=i-880) (by omega)
    rw [←run_add,show 880+(i-880)=i by omega] at b
    rw [reads b]; exact earlier.1 ⟨_,by omega⟩
  have f' : Full (run entry 891) (Port.advance (east origin 40)) := by
    rw [show 891=880+11 by decide,run_add]
    exact g.1.forward f (t:=11) (by decide)
  by_cases m : i<902
  · have b := s.1.forward f' (t:=i-891) (by omega)
    rw [←run_add,show 891+(i-891)=i by omega] at b
    rw [reads b];exact earlier.2.1 ⟨_,by omega⟩
  have f'' : Full (run entry 902) (roll (east origin 40)) := by
    rw [show 902=891+11 by decide,run_add]
    exact s.1.forward f' (t:=11) (by decide)
  have u : Displays (run entry 902) .one := (result.2.2.1 41 (by decide)).1
  have b := u.1.forward f'' (t:=i-902) (by omega)
  rw [←run_add,show 902+(i-902)=i by omega] at b
  rw [reads b];exact earlier.2.2 ⟨_,by omega⟩

end Rule30.Quick.Stop.Free.Tripwire.Pulse
