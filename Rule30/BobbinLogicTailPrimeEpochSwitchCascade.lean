import Rule30.BobbinLogicTailPrimeEpochSwitchRecur

/-!
One finite patch with a simultaneous hierarchy of recurrent gates.
Every second result of a counter and its signed test is the input pair
for the next counter. All times and indices are on the same orbit.
Higher results have no path back to any earlier raw prefix.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
namespace Field.Pair.Prime.Epoch.Half.Memory.Switch

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000

theorem crossing (s : Tape) (i k : Nat) : entry s i (2*k+1)=entry s (i+1) k := by
  unfold entry atGate
  rw [show 2^i*(2*k+1)+Chain.delay i=2^(i+1)*k+Chain.delay (i+1) by
    rw [Nat.mul_succ,Nat.pow_succ,Nat.mul_assoc,Chain.gap]
    omega]

def sequence (s : Tape) (R : Nat → Nat) (j : Nat) := Chain.changed (bank s R) j 0

/-- Both output bits are raw inputs of the next gate. The next
    invocation of that gate accepts the result of the intervening
    lower operation. -/
def Connected (s : Tape) (R : Nat → Nat) (g : Nat → Chain.Signs) :=
  ∀i,Device s R i (sequence s R) (g i) ∧ Plenty s R i ∧
    ∀k,
      let a := entry s i (2*k)
      let x := a (R i)
      let y := a (R (i+1))
      let z := a (R (i+2))
      let p := g i
      entry s i (2*k+1)=entry s (i+1) k ∧
      counter (entry s (i+1) k) R (i+1)=
        (y ^^ (x ^^ p.a),z ^^ (p.z ^^ ((x ^^ p.l) && (y ^^ p.r))))

variable {s : Tape} {d i : Nat} {R : Nat → Nat}

theorem Tower.connected (h : Tower s d R) (e : Edge s d) :
    ∃g,Connected s R g := by
  have a (i : Nat) : ∃g,Device s R i (sequence s R) g := by
    obtain ⟨g,c,_⟩ := h.live i (sequence s R)
    have p : Same (R (i+2)) s (program s 0) := by
      rw [program,Nat.mul_zero,Switch.start];exact fun _ _ => rfl
    exact ⟨g,same_device h p (fun _ _ => rfl) c⟩
  let g := fun i => Classical.choose (a i)
  refine ⟨g,fun i => ?_⟩
  have v : Device s R i (sequence s R) (g i) := Classical.choose_spec (a i)
  refine ⟨v,h.plenty 0 ?_ e,fun k => ?_⟩
  · rw [program,Nat.mul_zero,Switch.start];exact fun _ _ => rfl
  obtain ⟨_,_,b,f⟩ := v.2 (2*k)
  dsimp only
  rw [←crossing]
  exact ⟨rfl,Prod.ext (congrArg Prod.snd b) f⟩

/-- The reference payload is 19 with zeros after its high bit.
    The entire unbounded circuit shares that one initial row. -/
theorem connected : ∃d R g,Tower (input false empty) d R ∧ Connected (input false empty) R g := by
  obtain ⟨d,e⟩ := blank false
  obtain ⟨R,h⟩ := tower (installed false empty) e
  obtain ⟨g,c⟩ := h.connected e
  exact ⟨d,R,g,h,c⟩

end Field.Pair.Prime.Epoch.Half.Memory.Switch
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
