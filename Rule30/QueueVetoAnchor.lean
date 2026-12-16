import Rule30.QueueVetoBandTable

/-! A verified band crosses the repaired boundary and supplies the
next band's entire input condition. -/
namespace Rule30.QueueVeto.Hops
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Packet Plan.Packed MovingLink.Course
variable {x : Row} {b : Int} {w n t : Nat}

variable {d e : Band}

theorem block (h : d.holds x b) (l : n≤d.width)
    (c : ∀ v∈d.tails, agree n (d.val v) w=true) : Has x (b+1) n w := by
  obtain ⟨v,q,g⟩ := h
  exact g.replace l (c v q)

theorem link (h : trace x b 11 53) (p : d.holds (run x 53) b)
    (l : d.width=41+e.width)
    (a : ∀ v∈d.tails, v∈e.tails ∧
      agree d.width (d.val v) (join 1 41 0xb43a3761b3 (e.val v))=true) :
    Lower (run x 53) (b+41) 11 ∧ e.holds (run x 53) (b+41) := by
  obtain ⟨v,q,u⟩ := p
  obtain ⟨y,g⟩ := a v q
  have z := u.replace (Nat.le_refl _) g
  rw [l] at z
  obtain ⟨s,f⟩ := z.split
  constructor
  · intro i
    by_cases k : i<41
    · have r : ∀ j : Fin 41, (0xb43a3761b3:Nat).testBit (40-j.val)=ground 11 j.val :=
        by decide +kernel
      rw [show b+41-↑i=b+1+↑(40-i:Nat) by omega,←s _ (by omega)]
      exact r ⟨i,k⟩
    obtain ⟨j,rfl⟩ : ∃ j : Nat,i=j+41 := ⟨i-41,by omega⟩
    rw [show b+41-↑(j+41:Nat)=b-↑j by omega,h.2.phase (u:=12) (by decide),
      ground,ground,skew]
  refine ⟨v,y,?_⟩
  rw [show b+41+1=b+1+↑(41:Nat) by omega]
  exact f

theorem ready (h : Supply x b 151 (input true)) : one.holds x b := by
  let y := x (b+1+↑(151:Nat))
  have ok : ∀ z : Bool, ∃ v∈one.tails,
      agree 152 (join 1 151 (input true) z.toNat) (one.val v)=true := by decide +kernel
  obtain ⟨v,q,a⟩ := ok y
  exact ⟨v,q,(h.2.append (Band.literal x _)).replace (Nat.le_refl _) a⟩

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

theorem here (h : Supply x b 151 (input true)) :
    Link x b ∧ Lower (run x 53) (b+41) 11 ∧ two.holds (run x 53) (b+41) := by
  obtain ⟨g,f⟩ := Band.travel h.1 (ready h) firstLeg
  have r := link (e:=two) g f (by decide) (by decide +kernel)
  exact ⟨⟨h.hole 34 (by decide) (by decide) (by decide +kernel),g,r.1⟩,r⟩

theorem there (h : Lower x b 11) (p : two.holds x b) :
    Link x b ∧ Lower (run x 53) (b+41) 11 ∧ three.holds (run x 53) (b+41) := by
  obtain ⟨g,f⟩ := Band.travel h p secondLeg
  have r := link (e:=three) g f (by decide) (by decide +kernel)
  have m : Supply x b 41 (middle true) := ⟨h,block p (by decide) (by decide +kernel)⟩
  exact ⟨⟨m.hole 34 (by decide) (by decide) (by decide +kernel),g,r.1⟩,r⟩

theorem far (h : Lower x b 11) (p : three.holds x b) :
    trace x b 11 65 ∧ Pulse (run x 65) b := by
  obtain ⟨g,f⟩ := Band.travel h p lastLeg
  exact ⟨g,g.2.phase (by decide),block f (by decide) (by decide +kernel)⟩

end Rule30.QueueVeto.Hops
