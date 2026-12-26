import Rule30.SuccinctWestCubeCounterSix

/-! The six-ray update table is a law on actual Rule 30 rows. The
westernmost bit is digit five of m. The nearest extra bit to q is
digit zero. -/
namespace Rule30.Succinct.West.Wave.Cube.Counter.Six
open Plan.Packed
set_option Elab.async false
set_option maxHeartbeats 28000000
set_option maxRecDepth 12000
attribute [local irreducible] Rule30.run

def batch (m : Fin 64) : Fin 8 := ⟨m.val%8,by omega⟩
def lane (q : Bool) (m : Fin 64) := 8*q.toNat+m.val/8

theorem small (q : Bool) (m : Fin 64) : lane q m<16 := by
  unfold lane
  cases q <;> simp <;> omega

theorem slices : ∀a : Fin 8,∀i : Fin 29,
    ((landed a >>> (256*i.val)) % 2^240)=((bundle a >>> (256*i.val+16)) % 2^240) := by
  decide +kernel

theorem shift (a : Fin 8) (i j : Nat) (l : i<29) (b : j<240) :
    bit 256 (landed a) i j=bit 256 (bundle a) i (j+16) := by
  have h := congrArg (fun x : Nat => x.testBit j) (slices a ⟨i,l⟩)
  simp only [Nat.testBit_mod_two_pow,decide_eq_true b,Bool.true_and,Nat.testBit_shiftRight] at h
  rw [bit,bit,show 256*i+(j+16)=256*i+16+j by omega]
  exact h

theorem endSlice : ∀q m,∀i : Fin 29,
    bit 256 (landed (batch m)) i.val (lane q m+240)=
      bit 256 (bundle (batch (next q m))) i.val (lane q (next q m)) := by
  decide +kernel

variable {x : Row} {p : Int} {a : Fin 8} {j : Nat} {q : Bool} {m : Fin 64}

theorem part (h : View 29 x p 0 (bundle a) j) (b : j<256) :
    View 29 (run x 8576) (p+8576) 0 (landed a) j := by
  have z := spin h b 16
  rw [verified] at z
  exact z

theorem rotate (h : View 29 x p 0 (bundle a) j) (b : j<240) :
    View 29 (run x 8576) (p+8576) 0 (bundle a) (j+16) := by
  have z := part h (by omega)
  exact ⟨fun i l => (shift a i j l b).symm.trans (z.1 i l),z.2⟩

theorem bridge (h : View 29 x p 0 (bundle a) j) (b : j<16)
    (n : Nat) (l : n≤15) :
    View 29 (run x (8576*n)) (p+↑(8576*n:Nat)) 0 (bundle a) (j+16*n) := by
  induction n with
  | zero => simpa [Rule30.run] using h
  | succ n ih =>
    have z := rotate (ih (by omega)) (by omega)
    rw [←run_add,show 8576*n+8576=8576*(n+1) by omega,
      show p+↑(8576*n:Nat)+8576=p+↑(8576*(n+1):Nat) by omega,
      show j+16*n+16=j+16*(n+1) by omega] at z
    exact z

theorem advance (h : View 29 x p 0 (bundle (batch m)) (lane q m)) :
    View 29 (run x 137216) (p+137216) 0 (bundle (batch (next q m))) (lane q (next q m)) := by
  have b := small q m
  have z := part (bridge h b 15 (by decide)) (by omega)
  rw [←run_add,show 8576*15+8576=137216 by decide,
    show p+↑(8576*15:Nat)+8576=p+137216 by omega,show 16*15=240 by decide] at z
  exact ⟨fun i l => (endSlice q m ⟨i,l⟩).symm.trans (z.1 i l),z.2⟩

end Rule30.Succinct.West.Wave.Cube.Counter.Six
