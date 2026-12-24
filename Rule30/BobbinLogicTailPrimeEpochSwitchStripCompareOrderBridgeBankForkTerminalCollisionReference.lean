import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalCollision

/-! Until contact the packet sees only a two-cell moving sample
of one verified 16-tick strip. The distant gate, in contrast,
retains its computed value throughout that interval. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Collision
open Carrier (ray Agree)

variable {a b c d : Bool} {x : Row}
set_option maxHeartbeats 2000000

theorem prefixMatch (c d : Bool) : Agree 603577 (background c d) (tape middle) := by
  have h : word (code false false c d) 0 603578=word middle 0 603578 := by
    cases c <;> cases d <;> decide +kernel
  intro j l
  simpa [ray,Rule30.run,background,input] using same h j l

theorem settled (c d : Bool) :
    Agree 603582 (ray (background c d) 8) (ray (tape middle) 8) :=
  (configured false false c d).upper (values false false c d).1

theorem periodAt {y : Row} {i j : Nat} (s : Segment y i j)
    (k t : Nat) (l : k<j) : ray y t k=ray y (t%16) k := by
  have g := period s k (t/16) (t%16) l
  rwa [Nat.mod_add_div] at g

theorem fields (c d : Bool) (t n : Nat) (l : t<60488) (z : n≤1) :
    channel (background c d) t n=(evolve middle (t%16)).testBit (front t+n) := by
  have e : ray (background c d) t (↑(front t+n))=ray (tape middle) t (↑(front t+n)) := by
    by_cases h : t<8
    · exact (prefixMatch c d).after t _ (by unfold front;omega)
    exact remain (i:=603582) (settled c d) (show 8≤t by omega) _ (by unfold front;omega)
  rw [channel,←Int.natCast_add,e,periodAt (verify _ _ _ middleCheck) _ t
    (by unfold front;omega),atRay]

def tone (t : Nat) := (evolve middle (t%16)).testBit 603583

private theorem inverted : ∀r : Fin 16,
    (evolve late r.val).testBit 603583=(!(evolve middle r.val).testBit 603583) := by
  decide +kernel

theorem stored (g : load x a b c d) (t : Nat) (l : 8≤t) (u : t<60488) :
    ray x t 603583=(tone t ^^ (c && d)) := by
  rw [shadow g _ _ (by unfold front;omega) (by decide)]
  unfold tone
  have w : second (background c d)=(c && d) := (values false false c d).2
  cases e : c && d with
  | false =>
    have j := through (background c d) _ 603583 8 (settled c d)
      ((w.trans e).trans secondLow.symm)
    have h := remain j l (↑(603583:Nat)) (by decide)
    rw [periodAt (verify _ _ _ middleCheck) _ t (by decide),atRay] at h
    rwa [Bool.xor_false]
  | true =>
    have f : Agree 603582 (ray (background c d) 8) (ray (tape late) 8) :=
      fun i z => (settled c d i z).trans (agree i z)
    have j := through (background c d) _ 603583 8 f ((w.trans e).trans secondHigh.symm)
    have h := remain j l (↑(603583:Nat)) (by decide)
    rw [periodAt (verify _ _ _ lateCheck) _ t (by decide),atRay] at h
    rw [Bool.xor_true]
    exact h.trans (inverted ⟨t%16,by omega⟩)

theorem computed (g : load x a b c d) : ray x 8 603583=(c && d) := by
  have e : tone 8=false := by decide +kernel
  rw [stored g 8 (by decide) (by decide),e,Bool.false_xor]

theorem readable (g : load x a b c d) (t : Nat) (l : 8≤t) (u : t<60488) :
    ray x t 603583=(tone t ^^ ray x 8 603583) := by
  rw [computed g]
  exact stored g _ l u

theorem about (g : load x a b c d) : ray x 60487 603581=(!a) ∧
    ray x 60487 603582=false ∧ ray x 60487 603583=(!ray x 8 603583) := by
  have h : channel (background c d) 60487 0=true := by
    have p := fields c d 60487 0 (by decide) (by decide)
    exact p.trans (by decide +kernel)
  have f : channel (background c d) 60487 1=false := by
    have p := fields c d 60487 1 (by decide) (by decide)
    exact p.trans (by decide +kernel)
  have p := leading g 60487 (by decide)
  rw [h,Bool.xor_true] at p
  have e : tone 60487=true := by decide +kernel
  exact ⟨p,(shadow g _ _ (by decide) (by decide)).trans f,
    by rw [readable g 60487 (by decide) (by decide),e,Bool.true_xor]⟩

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Collision
