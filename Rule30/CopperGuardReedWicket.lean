import Rule30.CopperGuardReedHead
import Rule30.CouplerWicketListen
/-! Eight ticks after a Reed test the same site is a Wicket
entrance. A positive decision physically supplies its six-bit release
word. No copy, reset or intervention is used. -/
namespace Rule30.Copper.GuardReed
open Rotor.Front.Pair.Compass.Queue.Flare
open Center (word_bit)
open Center.Reverse (word short crop)
set_option maxRecDepth 8192
set_option Elab.async false
set_option maxHeartbeats 1300000

open Coupler

variable {x : Row} {b A : Int} {T k : Nat}

private theorem lookup : ∀a : Bool,∀v : Fin 256,(mask a 8).testBit v.val=true →
    (v.val%16=6 ∨ v.val%16=10 ∨ v.val%16=14) ∧
    ((Wicket.mask 0).testBit v.val=true ↔ a=false) ∧
    (v.val.testBit 3=false ↔ a=true) ∧ (a=true → v.val%64=54) := by
  decide +kernel

theorem wicket (g : Rest x b) :
    Wicket.Ready (run x 8) b ∧ (run x 8 (b+3)=false ↔ fires x b) := by
  let a := decide (input x b=8)
  have e : fires x b ↔ a=true := by unfold a;rw [decide_eq_true_eq,fires]
  have d := transit g e (t:=8) (by decide)
  obtain ⟨p,q,r,u⟩ := lookup a ⟨_,short (run x 8) b 8⟩ d.2
  dsimp only at p q r u
  have f : Wicket.Gate (run x 8) b := by
    rw [show 16=2^4 by decide,Port.shrink _ _ _ _ (by decide)] at p
    exact ⟨d.1.phase (by decide),p⟩
  rw [Wicket.start f] at q
  rw [word_bit _ _ (by decide)] at r
  rw [show 64=2^6 by decide,Port.shrink _ _ _ _ (by decide)] at u
  have m : Wicket.fire (run x 8) b ↔ a=true := by
    refine Classical.not_not.symm.trans ((not_congr q).trans ?_)
    cases a <;> decide
  exact ⟨⟨f,m.trans r.symm,fun y => u (m.mp y)⟩,r.trans e.symm⟩

theorem sample (h : Head (run x T) A) :
    Wicket.Ready (run x (T+8)) (A-7) ∧ run x (T+8) (A-4)=(!run x T A) := by
  obtain ⟨g,v⟩ := wicket (rest h)
  rw [run_add,show A-4=A-7+3 by omega]
  have p := v.trans (literal h)
  exact ⟨g,(show ∀u w : Bool,(u=false ↔ w=true) → u=(!w) by decide) _ _ p⟩

theorem current (g : Rest x b) (h : ∀j<k,¬test x b j) :
    Wicket.Low (run x 8) b k ↔ test x b k := by
  have q := (wicket (retain g h)).2
  rw [Wicket.Low,←run_add,Nat.add_comm 8,run_add]
  exact q

theorem firstLow (g : Rest x b) :
    Wicket.FirstLow (run x 8) b k ↔ onset x b k := by
  constructor
  · intro f
    have h : ∀j<k,¬test x b j := by
      intro j
      induction j using Nat.strongRecOn with
      | ind j ih =>
        intro v
        exact mt (current g (fun i a => ih i a (by omega))).mpr (f.2 j v)
    exact ⟨(current g h).mp f.1,h⟩
  intro h
  exact ⟨(current g h.2).mpr h.1,
    fun j l => mt (current g (fun i u => h.2 i (by omega))).mp (h.2 j l)⟩

end Rule30.Copper.GuardReed
