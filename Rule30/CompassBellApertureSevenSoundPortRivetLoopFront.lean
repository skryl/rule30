import Rule30.CompassBellApertureSevenSoundPortRivetLoopGate

/-! Propagation of one rightmost defect. A three-cell event to
the east of the defect agrees with the first lost oscillator
pulse. The result permits an arbitrary western continuation. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
open Watched.Control.Seven.Edge Packet
namespace Loop

variable {x y : Row} {j t : Nat}

private theorem preserved (a : Rightmost x y (pin j)) (u : Nat) (l : t+u<date j) :
    run x t (-↑u)=run y t (-↑u) := by
  apply (a.after t).2
  unfold pin
  omega

private theorem approach (s : Stage y high) (a : Rightmost x y (pin j))
    (h : date j≤t+7) (l : t<date j) : tick (run x t)=false := by
  have bits : ∀i : Fin 7,let r:=18+i.val
      (track 0).1.testBit r=false ∨
      (r+2<25 ∧ (track 2).1.testBit r=true) ∨
      (r+3<25 ∧ (track 3).1.testBit r=true) := by decide +kernel
  let r := t-26*j
  unfold date at h l
  have e : t=26*j+r := by unfold r;omega
  have u (n : Nat) (g : r+n<25) :
      run x t (-↑n)=(track n).1.testBit r := by
    rw [preserved a n (by unfold date;omega),e,rimAt s _ (by omega)]
  have w := bits ⟨r-18,by omega⟩
  simp only [show 18+(r-18)=r by omega] at w
  rcases w with m|⟨d,m⟩|⟨d,m⟩
  · have v : run x t 0=false := (u 0 (by omega)).trans m
    simp [tick,v]
  · have v : rim (run x t) 2=true := (u _ d).trans m
    simp [tick,gate,pulse,v]
  have v : rim (run x t) 3=true := (u _ d).trans m
  simp [tick,gate,pulse,v]

theorem present (s : Stage y high) (a : Rightmost x y (pin j)) (l : t<date j) :
    tick (run x t)=decide (t%13=12) ∧ ¬alarm.fires (run x t) := by
  have u := a.after t
  unfold pin at u
  refine ⟨?_,?_⟩
  · by_cases h : date j≤t+7
    · rw [approach s a h l,decide_eq_false (by unfold date at *;omega : t%13≠12)]
    rw [←(forever s (fun _=>rfl) t).2.1]
    unfold tick gate pulse rim
    rw [u.2 _ (by omega),u.2 _ (by omega),u.2 _ (by omega),u.2 _ (by omega),
      u.2 _ (by omega),u.2 _ (by omega),u.2 _ (by omega),u.2 _ (by omega)]
  rw [alarm_iff,u.2 _ (by omega),u.2 _ (by omega),u.2 _ (by omega),←alarm_iff]
  exact noAlarm s t

theorem breakAt (s : Stage y high) (a : Rightmost x y (pin j)) :
    Loss x (date j) := by
  have d := a.after (date j)
  rw [show pin j+↑(date j)=0 by unfold pin;omega] at d
  have q := endFace s j
  rw [Prod.mk.injEq,Prod.mk.injEq] at q
  have e : run x (date j) 0=false := Bool.eq_false_iff.mpr (fun g=>d.1 (g.trans q.1.symm))
  refine ⟨fun _ l=>present s a l,by unfold date;omega,e,?_⟩
  rw [alarm_iff,e,d.2 _ (by decide),d.2 _ (by decide),q.2.1,q.2.2]

theorem Loss.first (h : Loss x t) :
    tick (run x t)=false ∧ (∀u<t,¬alarm.fires (run x u)) :=
  ⟨by simp [tick,h.low],fun u g=>(h.before u g).2⟩

theorem Loss.period (h : Loss x t) (l : 13≤t) :
    tick (run x (t-13))=true ∧ tick (run x t)=false ∧
    ∀u,u+13<t → tick (run x (u+13))=tick (run x u) := by
  have d := h.due
  refine ⟨?_,h.first.1,?_⟩
  · rw [(h.before _ (by omega)).1,decide_eq_true (by omega)]
  intro u g
  rw [(h.before _ g).1,(h.before u (by omega)).1,show (u+13)%13=u%13 by omega]

def change (j : Nat) := Sentry.flip base (pin j)

theorem single (j : Nat) :
    change j (pin j)= !base (pin j) ∧ ∀i,i≠pin j → change j i=base i := by
  refine ⟨by simp [change,Sentry.flip,Tower.trial],?_⟩
  intro i l
  rw [change,Sentry.flip,Tower.trial,if_neg l]

theorem near (j : Nat) : Rightmost (change j) base (pin j) := by
  refine ⟨?_,fun i g=>(single j).2 i (by omega)⟩
  rw [(single j).1]
  cases base (pin j) <;> decide

theorem late (j : Nat) :
    Loss (change j) (date j) ∧
    (∀i<j,Pins (run (change j) (26*i+24)) true true) ∧
    Pins (run (change j) (26*j+24)) true false := by
  refine ⟨breakAt admitted (near j),?_,?_⟩
  · intro i g
    simpa only [decide_eq_true g] using contact admitted (near j) (Nat.le_of_lt g)
  simpa only [decide_eq_false (Nat.lt_irrefl j)] using contact admitted (near j) (Nat.le_refl j)

end Loop

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
