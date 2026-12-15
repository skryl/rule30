import Rule30.DoubleTapeQuadGateRun

/-!
Uniform period-101 stock and blank east for the entire family,
including arbitrarily long programs. At fixed payload cost the
patch length grows linearly with the number of instructions.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Quad.Gate
set_option Elab.async false

def erase (k : Nat) (p : Stream) (n : Nat) := clock k p n+stop k

theorem last (k : Nat) (p : Stream) (r : Schedule) (n : Nat) (s : State) :
    let z := run (input k p r n s) (erase k p n)
    Three.Down z Three.Finish.last ∧ ∃ q,Three.Mode z q := by
  have t := execute k p r n s (Nat.le_refl n)
  have a := terminal t.end t.2
  dsimp only
  rw [erase,run_add]
  exact ⟨a.2.1,_,a.2.2⟩

theorem blank (k : Nat) (p : Stream) (r : Schedule) (n : Nat) (s : State)
    {j : Int} (hi : 33≤j) : input k p r n s j=false := by
  rw [input,if_neg (by omega),Quad.blank _ _ hi]

def code (k : Nat) (p : List Bool → Stream) (r : List Bool → Schedule)
    (n : List Bool → Nat) (s : List Bool → State) : Encoding :=
  Seal.encode 33 (fun w => input k (p w) (r w) (n w) (s w)) (fun w => erase k (p w) (n w))

theorem encoded (k : Nat) (p : List Bool → Stream) (r : List Bool → Schedule)
    (n : List Bool → Nat) (s : List Bool → State) (w : List Bool) :
    (code k p r n s).row w=input k (p w) (r w) (n w) (s w) :=
  Seal.physical w (fun _ => blank _ _ _ _ _) (last _ _ _ _ _)

theorem watch (k : Nat) (p : List Bool → Stream) (r : List Bool → Schedule)
    (n : List Bool → Nat) (s : List Bool → State) (w : List Bool)
    (h : Fits k (p w) (n w)) (t : Nat) :
    (alarm (2*k)).fires (run ((code k p r n s).row w) t) ↔
      ∃ i, i<n w ∧ t=clock k (p w) i+3330 ∧ (r w i).enabled=true ∧
        Stream.state (p w) (s w) i=(r w i).target := by
  rw [encoded]
  exact exact_time h _ _ _

theorem linear (k : Nat) (p : List Bool → Stream) (r : List Bool → Schedule)
    (n : List Bool → Nat) (s : List Bool → State) (w : List Bool) :
    let t := erase k (p w) (n w)
    let a := ((code k p r n s).data w).length
    51*t/5+6137≤a ∧ a≤51*t/5+6218 := by
  simp only [code,Seal.encode,List.length_ofFn]
  exact Report.linear _

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Quad.Gate
