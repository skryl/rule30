import Rule30.ForwardRevise

/-!
The simultaneous reprogramming preserves the last unused instruction
stream once the finite script has run. Any earlier selector may change
independently. Only the last selector governs the new allocation.
-/
namespace Rule30.Twin.Dual.Bank.Gate
open RingScan

variable (f : Nat → Bool) (s : Pair) (p : List Bool)

theorem resume {n : Nat} (h : p.length≤n) :
    Ready (phase (revise s p f n) n) (base 0 n) (stateAt s p n) (f n) := by
  have a := launch s p n
  rw [finite _ _ _ h] at a
  have e := a.recode (f n)
  have same (j : Nat) (t : base 0 n≤j) :
      phase (revise s p f n) n j=replace (phase (initialRow s p) n) (base 0 n+14) (f n) j := by
    have z : retune (phase (initialRow s p) n) f n j=phase (initialRow s p) n j := by
      apply elsewhere
      intro i b
      have := distinct 0 b
      omega
    rw [show phase (revise s p f n) n=retune (phase (initialRow s p) n) f (n+1) by
      rw [phase,revise,reverse_cancel],retune,replace,replace,z]
  refine ⟨fun j u => (same _ (by omega)).trans (e.head j u),?_⟩
  funext j
  exact (same (base 0 n+40+j) (by omega)).trans (congrFun e.stock j)

def continuedState (f : Nat → Bool) (s : Pair) (p : List Bool) (n i : Nat) :=
  stateAt (result (stateAt s p n) (f n)) [] (i-(n+1))

theorem growing {n i : Nat} (h : p.length≤n) (a : n<i) :
    let v := continuedState f s p n i
    Ready (phase (revise s p f n) i) (base 0 i) v (command v) := by
  change n+1≤i at a
  induction a with
  | refl =>
    dsimp only [continuedState]
    rw [Nat.sub_self]
    exact advance n (resume f s p h)
  | @step i b ih =>
    have e : continuedState f s p n (i+1)=
        result (continuedState f s p n i) (command (continuedState f s p n i)) := by
      rw [continuedState,Nat.add_comm i 1,Nat.add_sub_assoc b 1,Nat.add_comm 1,stateAt,choice,
        List.getElem?_eq_none (by simp)]
      rfl
    change Ready (phase (revise s p f n) (i+1)) _ (continuedState f s p n (i+1)) _
    rw [e]
    exact advance i ih

theorem future {n i m : Nat} (h : p.length≤n) (a : n<i) (b : i≤m) :
    let v := continuedState f s p n i
    let x := frame 0 (revise s p f n) m
    let j := base 0 i
    ports (x 0) j=v ∧ x 0 (j+14)=command v ∧
      x 1 (j+14)=(v.a ^^ v.b) ∧ x 2 (j+32)=(v.a ^^ v.b) ∧
      x 2 (j+34)=v.a ∧ ports (x 6) (j+70)=rotate v := by
  let y := revise s p f n
  have u : base 0 i+110≤span 0 i := Nat.le_refl _
  have same (r j : Nat) (w : j<span 0 i) :
      frame 0 y m r j=passes (phase y i) r j := by
    rw [retained 0 _ b _ _ w,timed _ _ _ _ _ (Nat.lt_of_lt_of_le w (wider _ (by omega))),
      count,passes_add]
    rfl
  have e := growing f s p h a
  have t := e.intermediate.2.2
  have d := e.transfer.read.1
  rw [computed] at t d
  dsimp only
  rw [read_ports (i:=base 0 i) (by omega) (same 0),same 0 _ (by omega),same 1 _ (by omega),
    same 2 _ (by omega),same 2 _ (by omega),read_ports (i:=base 0 i+70) (by omega) (same 6)]
  have g := congrArg Pair.a (computed (continuedState f s p n i))
  exact ⟨e.read.1,e.read.2,e.changes.trans g,t.1,t.2,d⟩

theorem diagnostic_next {n : Nat} (h : p.length≤n) :
    let z := atTime (diagnostic s p f n) (stamp 0 (n+1) 0-stamp 0 n 0)
    ports z (base 0 (n+1))=result (stateAt s p n) (f n) := by
  have t := gap 0 n
  have c : stamp 0 n 0≤stamp 0 (n+1) 0 := chronology _ (by omega) (by unfold count;omega)
  have u : base 0 (n+1)+40≤span 0 (n+1) := by unfold base span cover;omega
  dsimp only
  rw [read_ports u (later_agreement f s p n _),frame,following,Nat.add_sub_of_le c]
  have e := (future f s p h (Nat.lt_succ_self n) (Nat.le_refl _)).1
  rw [continuedState,Nat.sub_self] at e
  exact e

end Rule30.Twin.Dual.Bank.Gate
