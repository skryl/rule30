import Rule30.CouplerStripeSelectBankVotePivotCycle

/-! The existing 29-bit launch word and three extra
cells pick out all the 32768-tick returns. The local phase cell
distinguishes an update from an address decision. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Pivot
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right Shared)
attribute [local irreducible] Switch.Register.right Carrier.ray

def Stamp (x : Row) := Depth.Launch x ∧ x (-3)=false ∧ x (-5)=false ∧ x (-10)=false

variable {x : Row} {b c : Bool}

theorem ready (h : State x b c) : Fork.Ready x false := by
  intro i
  rw [h.fixed _ (by omega),←Triple.included]
  exact Triple.initial false false true i

theorem seen (h : State x b c) : Stamp x := by
  refine ⟨Triple.launchAgain (ready h),?_,?_,?_⟩ <;>
    exact (h.fixed _ (by decide)).trans (Depth.origin _ _ (by decide))

theorem half (h : State x b c) : right x 16384 (-10)=true := by
  have e : Select.evolve 0x1bc5a7a76000 16384=0x1bc5a7a7600b := by
    rw [show 16384=8192+8192 by decide,Select.add,part0,part1]
  have v : right (Depth.base true) 16384 (-10)=true := by
    have u := Select.sound (show Select.Match (Depth.base true) (-13) 0x1bc5a7a76000
      (3+2*16384+1) from fun j _ => initial j) 16384 3 (by omega)
    rw [e] at u
    exact u
  exact (h.fixed.after 16384 _ (by decide)).trans v

theorem detect (h : State x false c) (t : Nat) : Stamp (right x t) ↔ t%32768=0 := by
  constructor
  · rintro ⟨s,p,q,r⟩
    have g := ready h
    have a := (Triple.launch g t).mp s
    have u : t%8192=0 := by
      by_cases y : t%8192=4096
      · have z := ((Triple.exactMark g t).mpr y).2
        rw [p] at z
        contradiction
      omega
    have v : t%16384=0 := by
      by_cases y : t%16384=8192
      · have z : right x (Fork.turn (t/16384)) (-5)=true :=
          (Fork.history g (t/16384)).read.address.mark
        rw [show Fork.turn (t/16384)=t by unfold Fork.turn;omega,q] at z
        contradiction
      omega
    by_cases y : t%32768=16384
    · let k := t/65536
      have m : t=65536*k+16384 ∨ t=turn k+16384 := by unfold turn;dsimp [k];omega
      cases m with
      | inl e => rw [e,Switch.Register.add,half (visit h k)] at r;contradiction
      | inr e => rw [e,Switch.Register.add,half (atTurn h k)] at r;contradiction
    omega
  intro u
  obtain e|e : t=65536*(t/65536) ∨ t=turn (t/65536) := by unfold turn;omega
  · rw [e];exact seen (visit h _)
  rw [e];exact seen (atTurn h _)

theorem updates (h : State x false c) (t : Nat) :
    Stamp (right x t) ∧ right x t (-12)=true ↔ ∃n,t=turn n := by
  constructor
  · rintro ⟨u,b⟩
    rw [detect h] at u
    have e : t≠65536*(t/65536) := by
      intro l
      rw [l,(visit h _).phase] at b
      contradiction
    exact ⟨t/65536,by unfold turn;omega⟩
  rintro ⟨n,rfl⟩
  exact ⟨seen (atTurn h n),(atTurn h n).phase⟩

theorem decides (h : State x false c) (t : Nat) (l : 0<t) :
    Stamp (right x t) ∧ right x t (-12)=false ↔ ∃n,t=ask n := by
  constructor
  · rintro ⟨u,b⟩
    rw [detect h] at u
    have e : t≠turn (t/65536) := by
      intro z
      rw [z,(atTurn h _).phase] at b
      contradiction
    exact ⟨t/65536-1,by unfold turn at e;unfold ask;omega⟩
  rintro ⟨n,rfl⟩
  exact ⟨seen (atAsk h n),(atAsk h n).phase⟩

end Rule30.WriteChain.Select.Bank.Vote.Pivot
