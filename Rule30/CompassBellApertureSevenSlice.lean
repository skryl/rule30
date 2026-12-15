import Rule30.CompassBellApertureSevenPairCircuit

/-!
A crossing certifies a prefix at the end of a complete transit.
The next finite part of the flight can end at any clock phase.
-/
namespace Rule30.Watched.Control.Seven.Edge

def portion : Nat → Nat → Motion.Program
  | _,0 => []
  | d,l+1 => .pulse (clock d) :: portion (d+1) l

theorem Prefix.tick {s : Row} {m x d : Nat} (h : Prefix s (m+1) x) (l : Live d s) :
    Prefix (step s) m (Watched.tick (clock d) x) := by
  intro i u
  rw [step,h _ (by omega),show (1:Int)+↑i+1=1+↑(i+1:Nat) by omega,h _ (by omega)]
  cases i with
  | zero =>
    rw [show (1:Int)+↑(0:Nat)-1=0 by decide,centerBit l,Watched.tick_zero]
  | succ k =>
    rw [show (1:Int)+↑(k+1:Nat)-1=1+↑k by omega,h _ (by omega),Watched.tick_next]

theorem Prefix.part {s : Row} {m x d k : Nat}
    (h : Prefix s (m+k) x)
    (l : ∀ i : Int,i≤0 → s i=wall d i)
    (q : ∀ i<k,¬alarm.fires (run s i)) :
    Prefix (run s k) m (Motion.result (portion d k) x) := by
  induction k generalizing s x d with
  | zero => exact h
  | succ k ih =>
    have a : Live d s := ⟨l,q 0 (by omega)⟩
    have b : ∀ i<k,¬alarm.fires (run (step s) i) := by
      intro i u
      change ¬alarm.fires (run (run s 1) i)
      rw [←run_add]
      exact q _ (by omega)
    rw [Nat.add_comm k 1,run_add]
    rw [Nat.add_comm 1 k]
    exact ih (h.tick a) (restores a) b

def sliceCheck (q k m w : Nat) :=
  Motion.check 1 m (· == w) (portion 0 k) ⟨32+15*q,[train q 0x77c657c1]⟩

theorem Crossing.slice {s : Row} {t q k m w : Nat} (h : Crossing s t q)
    (u : ∀ i<t+k,¬alarm.fires (run s i)) (e : sliceCheck q k m w=true) :
    Prefix (run s (t+k)) m w := by
  let z := run s t
  let r := m+k+32+15*q
  let x := capture z r
  have b : Prefix z (m+k) x := fun i a => (captured z r i (by unfold r;omega)).symm
  have p : x%2^(32+15*q)=train q 0x77c657c1 := by
    have a : train q 0x77c657c1<2^(32+15*q) := by
      clear h u e b x r
      induction q with
      | zero => decide
      | succ q ih =>
        rw [train,extend,Motion.prepend,show 32+15*(q+1)=15+(32+15*q) by omega,Nat.pow_add]
        have b := Nat.mod_lt brick (show 0<2^15 by decide)
        omega
    rw [←Nat.mod_eq_of_lt a]
    apply Match.clip
    intro i l
    rw [show x=capture z r by rfl,captured _ _ _ (by unfold r;omega)]
    exact h.word i l
  obtain ⟨_,v⟩ := Motion.sound (x:=x)
    (p:=⟨32+15*q,[train q 0x77c657c1]⟩) (List.mem_singleton.mpr p) e
  have y : Stable z := by
    obtain ⟨j,_,g⟩ := h.front
    intro i a
    rw [show z=run s t by rfl,g _ (by omega),row,left _ _ a]
  have a := b.part y (fun i l => by unfold z;rw [←run_add];exact u _ (by omega))
  rw [run_add]
  intro i l
  exact (a i l).trans (Match.same (beq_iff_eq.mp v) i l)

end Rule30.Watched.Control.Seven.Edge
