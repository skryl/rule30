import Rule30.SuccinctWestCubeCounterTable

/-! The first fifteen section transitions preserve the section tag.
The sixteenth restores the old 23 rays and adds the two-bit charge. -/
namespace Rule30.Succinct.West.Wave.Cube.Counter
open Plan.Packed
open Four (lane)
set_option Elab.async false
set_option maxHeartbeats 5800000
set_option maxRecDepth 12000
attribute [local irreducible] Rule30.run

def carry (u v e : Bool) := !u && v && !e
def gate (u v e q : Bool) := (u && !v) || ((u == v) && !e && q)
def charge (u v e q : Bool) := (carry u v e).toNat+2*(gate u v e q).toNat
def add (m : Fin 4) (a : Nat) : Fin 4 := ⟨(m.val+a)%4,by omega⟩

theorem middle : ∀m : Fin 4,∀i : Fin 2,∀j : Fin 240,
    bit 256 (tail m) i.val j.val=bit 256 (head m) i.val (j.val+16) := by decide +kernel

theorem finish : ∀u v e q,∀m : Fin 4,∀i : Fin 2,
    bit 256 (tail m) i.val (lane u v e q+240)=
      bit 256 (head (add m (charge u v e q))) i.val (lane u v e q) := by decide +kernel

theorem small : ∀u v e q,lane u v e q<16 := by decide

variable {x : Row} {p : Int} {m : Fin 4} {j : Nat} {u v e q : Bool}

theorem part (h : View 25 x p 0 (bundle m) j) (b : j<256) :
    View 25 (run x 8576) (p+8576) 0 (landed m) j := by
  have a := spin h b 16
  rw [verified] at a
  exact a

theorem rotate (h : View 25 x p 0 (bundle m) j) (b : j<240) :
    View 25 (run x 8576) (p+8576) 0 (bundle m) (j+16) := by
  have z := part h (by omega)
  refine ⟨fun i l => ?_,z.2⟩
  rw [←z.1 i l,bundle,landed]
  by_cases a : i<2
  · rw [join_left (by omega) a,join_left (by omega) a]
    exact (middle m ⟨i,a⟩ ⟨j,b⟩).symm
  rw [join_right (by omega),join_right (by omega)]
  have e := Roll.reindex ⟨i-2,by omega⟩ ⟨j,by omega⟩
  dsimp only at e
  rw [Nat.mod_eq_of_lt (show j+16<256 by omega)] at e
  exact e.symm

theorem bridge (h : View 25 x p 0 (bundle m) j) (b : j<16)
    (n : Nat) (l : n≤15) :
    View 25 (run x (8576*n)) (p+↑(8576*n:Nat)) 0 (bundle m) (j+16*n) := by
  induction n with
  | zero => simpa [Rule30.run] using h
  | succ n ih =>
    have a := rotate (ih (by omega)) (by omega)
    rw [←run_add,show 8576*n+8576=8576*(n+1) by omega,
      show p+↑(8576*n:Nat)+8576=p+↑(8576*(n+1):Nat) by omega,
      show j+16*n+16=j+16*(n+1) by omega] at a
    exact a

theorem advance (h : View 25 x p 0 (bundle m) (lane u v e q)) :
    View 25 (run x 137216) (p+137216) 0
      (bundle (add m (charge u v e q))) (lane u v e q) := by
  have b := small u v e q
  have z := part (bridge h b 15 (by decide)) (by omega)
  rw [←run_add,show 8576*15+8576=137216 by decide,
    show p+↑(8576*15:Nat)+8576=p+137216 by omega,show 16*15=240 by decide] at z
  refine ⟨fun i l => ?_,z.2⟩
  rw [←z.1 i l,bundle,landed]
  by_cases a : i<2
  · rw [join_left (by omega) a,join_left (by omega) a]
    exact (finish u v e q m ⟨i,a⟩).symm
  rw [join_right (by omega),join_right (by omega)]
  have r := Roll.reindex ⟨i-2,by omega⟩ ⟨lane u v e q+240,by omega⟩
  dsimp only at r
  rw [show (lane u v e q+240+16)%256=lane u v e q by omega] at r
  exact r.symm

end Rule30.Succinct.West.Wave.Cube.Counter
