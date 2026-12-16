import Rule30.QueueVetoRelay
import Rule30.QueueVetoIdleTable
import Rule30.QueueVetoControlTable

/-! All three outcomes of the two-control relay survive arbitrary
initial data east of cell 115. The diagnostic is a separate run. -/
namespace Rule30.QueueVeto.Relay
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Packet Plan.Packed
open MovingLink MovingLink.Relay

variable {x : Row} {b : Int} {w n t : Nat}

theorem dark (h : Loaded x b 106 (word false false)) :
    trace x b 3 187 ∧ Locked (run x 187) (b+41) 7 := by
  have p : idle.holds x b := extend h.2 (by decide) (by decide +kernel)
  have a : trace x b 3 187 ∧ Has (run x 187) (b+1) 52 0x34f64c7e4ea38 :=
    travel h.1 p rested
  refine ⟨a.1,?_,0x1a7,by decide,?_⟩
  · intro i
    by_cases k : i<41
    · have g : ∀ j : Fin 41, (0x34f64c7e4ea38:Nat).testBit (40-j.val)=ground 7 j.val :=
        by decide +kernel
      rw [show b+41-↑i=b+1+↑(40-i:Nat) by omega,←a.2 _ (by omega)]
      exact g ⟨i,k⟩
    obtain ⟨j,rfl⟩ : ∃ j : Nat,i=j+41 := ⟨i-41,by omega⟩
    rw [show b+41-↑(j+41:Nat)=b-↑j by omega,a.1.2.phase (u:=8) (by decide),
      ground,ground,skew]
  intro i l
  have z : ∀ j : Fin 11, (0x1a7:Nat).testBit j.val=
      (0x34f64c7e4ea38:Nat).testBit (41+j.val) := by decide
  rw [show b+41+1+↑i=b+1+↑(41+i:Nat) by omega,←a.2 _ (by omega)]
  exact z ⟨i,l⟩

theorem mute (h : Loaded x b 106 (word false false)) : Off x b := by
  obtain ⟨g,k⟩ := dark h
  exact hush g k.forever

theorem early {r : Bool} (h : Loaded x b 48 (word true r)) :
    trace x b 3 112 ∧ Pulse (run x 112) b := by
  have f : front.holds x b :=
    ⟨44,by decide,h.2.replace (by decide) (by cases r <;> decide +kernel)⟩
  have g := verified h.1 f earlyPath
  exact ⟨g.1,g.1.2.phase (by decide),g.2⟩

theorem controls {a r : Bool} (h : Loaded x b 115 (word a r)) (j : Nat) :
    if a || r then
      let u := (if a then 112 else 294)+129*j
      First x (b-41*↑j) u ∧ Pulse (run x u) (b-41*↑j)
    else Off x b := by
  cases a
  · cases r
    · exact mute (h.take (by decide) (by decide +kernel))
    exact late h j
  obtain ⟨p,f⟩ := early (r:=r) (h.take (by decide) (by simp [agree]))
  exact deliver p f j

set_option maxRecDepth 4096 in
theorem edited (h : Loaded x b 115 (word false true)) :
    let y := veto (run x 53) (b+41)
    Off y (b+41) ∧ Locked (run y 108) (b+41) (3+108) := by
  have f := (cross h).2
  let y := veto (run x 53) (b+41)
  have g : Loaded y (b+41) 56 (payload true ^^^ 2^30) := by
    constructor
    · intro i
      rw [show y=veto (run x 53) (b+41) from rfl,veto,if_neg (by omega),f.1]
    intro i l
    unfold y
    rw [veto]
    split
    · rw [show i=30 by omega]
      decide +kernel
    rw [Nat.testBit_xor,Nat.testBit_two_pow,decide_eq_false (by omega),
      Bool.xor_false,f.2 _ l]
  have q : stop.holds y (b+41) := ⟨40,by decide,g.2.replace (by decide) (by decide +kernel)⟩
  exact Coupler.closed g.1 q stopped

end Rule30.QueueVeto.Relay
