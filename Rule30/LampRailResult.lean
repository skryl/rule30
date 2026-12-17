import Rule30.LampRailPair
import Rule30.LampRelayResult

/-!
A hit of the fixed 23-cell detector on a compiled row certifies the
XOR and both changes. All eight diagnostic experiments test that very
detector. A true input produces arbitrarily late pairs of opposite
decisions, a false one no hits.
-/
namespace Rule30.Quick.LampRail
open LampRelay (literal)
open Seven.Jump (saved)
set_option Elab.async false
set_option maxHeartbeats 2800000
set_option maxRecDepth 11000

variable {u : Row} {t : Nat}

/-- The test taken one tick past the high gate, for all settings of
the two operands and the value left at their meeting site. -/
theorem Gate.literal (p : Gate u t) (a b c : Bool) :
    LampRelay.literal.fires (step (trial u t a b c)) ↔ (armed u t b && c)=true := by
  obtain ⟨y,h,d⟩ := p.continues a b c
  have r := (p.table a b c).alarm
  rw [show 8=1+7 by decide,run_add] at r
  change alarm.fires (run (step (trial u t a b c)) 7) ↔ _ at r
  rw [d,h.1.readout,and_iff_right rfl] at r
  rw [d,LampRelay.decoded h.1,LampNand.zero_iff]
  exact r

theorem Meeting.literal (p : Meeting u) :
    LampRelay.literal.fires (run u 8) ↔ report u=true := by
  let v := source u
  have r := p.start.literal (v 1) (v 5) (v 1 ^^ v 5)
  have l := p.start.visible.1
  dsimp only [v] at r
  rw [actual p.start.visible,source,←run_add,
    show date u+(7-date u)=7 by unfold phase at l;omega] at r
  exact r

theorem Decision.literal (p : Decision u) (a c : Bool) :
    LampRelay.literal.fires (step (testAt u a (u 1) c)) ↔ c=true := by
  have k := p.values.2.2.2.2.2.2
  rw [request,p.values.2.1] at k
  rw [testAt,p.1.start.literal,k,Bool.true_and]

theorem Pair.opposite (p : Pair u) :
    ¬literal.fires (run u 8) ∧ literal.fires (run u 16) := by
  rw [p.first.literal,p.high,show 16=8+8 by decide,run_add,p.second.1.literal]
  exact ⟨by decide,p.second.2⟩

variable (n : Nat) (g : Fin 16) (a b : Bool) (w : List Bool)

/-- Every literal hit, including the first one on this encoding. -/
theorem provenance (e : literal.fires (run ((LampRelay.code n g).row (a::b::w)) t)) :
    4271+70*n≤t ∧ Decision (run ((LampRelay.code n g).row (a::b::w)) (t-8)) := by
  refine ⟨(LampRelay.provenance n g a b w e).1,?_⟩
  rw [LampRelay.encoded] at e ⊢
  obtain ⟨y,i,rfl,d⟩ := (LampRelay.low n g a b (saved w) t).mp e
  have l := LampRelay.later n g a b (saved w) d
  cases i with
  | zero => omega
  | succ i =>
    have h := LampRelay.ready n g a b (saved w)
    rw [show LampRelay.launch n+8*(i+1)-8=LampRelay.launch n+8*i by omega,
      LampRelay.input,←LampRelay.shift,(LampRelay.agrees g a b).mpr y,LampRelay.active,h.round]
    exact decision (h.stable i) ((LampNand.zero_iff _).mp d)

theorem listening (r : Nat) :
    let z := (LampRelay.code n g).row (a::b::w)
    Program.value g a b=true ↔
      ∃ t, r≤t ∧ t<max r (4263+70*n)+1208 ∧
        literal.fires (run z t) ∧ Decision (run z (t-8)) := by
  dsimp only
  constructor
  · intro p
    obtain ⟨⟨s,k,h,e,_⟩,_⟩ := (LampRelay.listening n g a b w r).mp p
    exact ⟨s,k,h,e,(provenance n g a b w e).2⟩
  rintro ⟨s,_,_,e,_⟩
  exact (LampRelay.detects n g a b w).mp ⟨s,e⟩

/-- The first opening, both intermediate gates and the low return
all occur after the chosen start time. -/
theorem consecutive (r : Nat) :
    let z := (LampRelay.code n g).row (a::b::w)
    Program.value g a b=true ↔
      ∃ t, r≤t ∧ t<max r (4263+70*n)+1408 ∧ Pair (run z t) := by
  dsimp only
  constructor
  · intro y
    obtain ⟨j,l,k,p⟩ := pairs (LampRelay.ready n g a b (saved w)) ((r-LampRelay.launch n+7)/8)
    have v : LampRelay.launch n=4263+70*n := by unfold LampRelay.launch Seven.Jump.time;omega
    refine ⟨LampRelay.launch n+8*j,by omega,by omega,?_⟩
    rw [LampRelay.encoded,LampRelay.input,←LampRelay.shift,
      (LampRelay.agrees g a b).mpr y,LampRelay.active]
    exact p
  rintro ⟨s,_,_,p⟩
  exact (LampRelay.detects n g a b w).mp ⟨s+16,by rw [run_add];exact p.opposite.2⟩

end Rule30.Quick.LampRail
