import Rule30.CompassShort

/-!
The detector stays exact through the last instruction and then
remains silent at every later tick with the short compiler.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Port.Wake.Write
open Ruler

set_option maxRecDepth 12000
set_option maxHeartbeats 8000000

private def testTail (v d : Nat) : Nat → Bool
  | 0 => true
  | n+1 => (!decide (LowEq (v >>> (781-d)) (v >>> (882-d)) 299)) &&
      testTail (E v) (d+1) n

private theorem tailCert : testTail signature 0 706=true := by decide +kernel

private theorem tailMiss {d t n : Nat} (h : testTail (evolve signature d) d n=true)
    (lo : d≤t) (hi : t<d+n) :
    ¬LowEq (evolve signature t >>> (781-t)) (evolve signature t >>> (882-t)) 299 := by
  induction n generalizing d with
  | zero => omega
  | succ n ih =>
    rw [testTail,Bool.and_eq_true,Bool.not_eq_true',decide_eq_false_iff_not] at h
    by_cases e : d=t
    · subst t;exact h.1
    refine ih (d:=d+1) ?_ (by omega) (by omega)
    rw [evolve_add]
    exact h.2

variable {p : Program} {x : Row} {i n w t : Nat}

theorem tailNo (h : Mark x) (hi : t≤705)
    (late : run x t=epoch (short p n w) n) : False := by
  apply tailMiss (d:=0) (n:=706) (t:=t) tailCert (by omega) (by omega)
  apply low
  intro j hj
  rw [Nat.testBit_shiftRight,Nat.testBit_shiftRight,
    ← sameCone (t:=t) (i:=781-t+j) h (by omega),
    ← sameCone (t:=t) (i:=882-t+j) h (by omega),frame,frame,late]
  have a := terminated p n w 0 (-1681+↑(781-t+j:Nat)+t) (by omega)
  have b := terminated p n w 0 (-1681+↑(882-t+j:Nat)+t) (by omega)
  rw [run] at a b
  rw [a,b,stock,stock]
  apply bit.same
  omega

theorem pass (p : Program) (w : Nat) (lt : i<n) (hi : t<2634) :
    detector.fires (run (short p n w) (2634*i+t)) ↔ t=953 ∧ answer p (startWord w) i=true := by
  have e := short_active p w lt
  by_cases remains : i+1<n
  · exact e.detector (short_active p w remains).band hi
  obtain ⟨⟨u,a⟩,r⟩ := e
  rw [run_add,fires]
  change Mark (run (epoch (short p n w) i) t) ∧ _ ↔ _
  by_cases z : t=953
  · subst t
    exact ⟨fun q => ⟨rfl,(a.saved r).symm.trans q.2⟩,
      fun q => ⟨a.mark,(a.saved r).trans q.2⟩⟩
  simp only [z,false_and,iff_false]
  rintro ⟨mark,_⟩
  by_cases early : t<953
  · apply mark.noRepeat (t:=953-t) (by omega) (by omega)
    rw [←run_add,show t+(953-t)=953 by omega]
    exact a.mark
  by_cases near : t≤953+978
  · apply a.mark.noRepeat (t:=t-953) (by omega) (by omega)
    rw [←run_add,show 953+(t-953)=t by omega]
    exact mark
  apply tailNo (p:=p) (n:=n) (w:=w) (t:=2634-t) mark (by omega)
  rw [←run_add,show t+(2634-t)=2634 by omega,←epoch_next,show i+1=n by omega]

theorem reportsShort (p : Program) (n w t : Nat) :
    detector.fires (run (short p n w) t) ↔
      ∃ i<n, t=2634*i+953 ∧ answer p (startWord w) i=true := by
  constructor
  · intro h
    by_cases late : 2634*n≤t
    · apply (silent p n w (t-2634*n)).elim
      rw [epoch,← run_add,Nat.add_sub_of_le late]
      exact h
    let i := t/2634
    have e : t=2634*i+t%2634 := by unfold i;omega
    rw [e] at h
    have lt : i<n := by unfold i;omega
    have z := (pass p w lt (show t%2634<2634 by omega)).mp h
    exact ⟨i,lt,by omega,z.2⟩
  rintro ⟨i,lt,rfl,q⟩
  exact (pass p w lt (by decide)).mpr ⟨rfl,q⟩

end Rule30.Rotor.Front.Pair.Compass.Port.Wake.Write
