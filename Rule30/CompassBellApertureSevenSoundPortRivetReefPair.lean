import Rule30.CompassBellApertureSevenSoundPortRivetReefTable

/-! Two literal bits produce all four contact pairs after one
quiet lap. At the second contact site four is their XOR. The
unique low implication result leads to a permanent lock. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
open Watched.Control.Seven.Edge Packet
namespace Reef

structure Input (x : Row) (a b : Bool) : Prop where
  lower : Lower x 0 8
  data : Has x 1 17 (base a b)

variable {x : Row} {a b : Bool}

theorem mounted (a b : Bool) : Input (lay 0 8 (base a b)) a b :=
  ⟨lower _ _ _,fun i _=>(upper _ _ _ i).symm⟩

theorem Input.literal (h : Input x a b) : x 7=a ∧ x 10=b :=
  ⟨(h.data 6 (by decide)).symm.trans (by cases a <;> cases b <;> decide),
   (h.data 9 (by decide)).symm.trans (by cases a <;> cases b <;> decide)⟩

theorem Input.first (h : Input x a b) : Ready x ∧ read x=false := by
  have p : x 1=false := (h.data 0 (by decide)).symm.trans
    (by cases a <;> cases b <;> decide)
  have q : x 2=false := (h.data 1 (by decide)).symm.trans
    (by cases a <;> cases b <;> decide)
  have r : x 3=false := (h.data 2 (by decide)).symm.trans
    (by cases a <;> cases b <;> decide)
  have s : x 4=true := (h.data 3 (by decide)).symm.trans
    (by cases a <;> cases b <;> decide)
  exact ⟨⟨h.lower,p,by simp [r]⟩,by simp [read,Free.check,q,s]⟩

theorem Input.band (h : Input x a b) : Band x (panel a b 0) := by
  rw [starts]
  exact ⟨_,by simp,h.data⟩

theorem Input.second (h : Input x a b) :
    run x 13 2=(!a) ∧ run x 13 3=(!a && !b) ∧ run x 13 4=(a ^^ b) := by
  have m := (walk (panel a b) h.lower h.band (k:=13)
    (fun i l=>entries a b ⟨i,l⟩)).2.face (pairRead a b)
  exact ⟨(m 1 (by decide)).symm.trans (by cases a <;> cases b <;> decide),
    (m 2 (by decide)).symm.trans (by cases a <;> cases b <;> decide),
    (m 3 (by decide)).symm.trans (by cases a <;> cases b <;> decide)⟩

theorem Input.value (h : Input x a b) : read (run x 13)=(!a || b) := by
  rw [read,h.second.1,h.second.2.2]
  cases a <;> cases b <;> decide

theorem Input.lock (h : Input x true false) : Quiet x ∧ Steady x := by
  have e (i : Nat) (l : i<18) :
      Edge (8+i) (panel true false i) (panel true false (i+1)) := by
    by_cases u : i<13
    · exact entries _ _ ⟨i,u⟩
    obtain ⟨k,rfl⟩ : ∃k:Nat,i=13+k := ⟨i-13,by omega⟩
    exact follow ⟨k,by omega⟩
  obtain ⟨q,m⟩ := walk _ h.lower h.band e
  exact quietOf h.first.1 (safePath q (m.lock q.2 quietTable))

theorem Input.result (h : Input x a b) :
    (Sound.alarmBit.eventually x ↔ (a=true → b=true)) ∧
      (if !a || b then Loss x 1 else Steady x) := by
  cases m : (!a || b) with
  | false =>
    have v : a=true ∧ b=false := by cases a <;> cases b <;> simp_all
    obtain ⟨rfl,rfl⟩ := v
    have z := h.lock.2
    exact ⟨iff_of_false (fun ⟨t,u⟩=>(z.1 t).1.silent u)
      (fun u=>Bool.false_ne_true (u rfl)),z⟩
  | true =>
    have t : Trigger x 1 := by
      refine ⟨?_,h.value.trans m⟩
      intro k l
      rw [show k=0 by omega]
      exact h.first.2
    have v := h.first.1.loss t
    exact ⟨iff_of_true ⟨_,v.fires⟩ (fun u=>by simpa [u] using m),v⟩

end Reef

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
