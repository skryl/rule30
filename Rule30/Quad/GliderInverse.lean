import Rule30.Quad.GliderRewind

/-!
A sixteen-ray synchronization check for the inverse scan. Even when
the incoming pair is arbitrary, this many outputs of a track tile
determine its first two predecessor rays. Rewinding any finite
computation thus changes at most one new track tile per tick.
-/
namespace Rule30.Quad.Glider.Courier
open Packet Ruler

private def recover (a : Nat) : Nat → Bool → Bool → Bool × Bool
  | 0,b,c => (b,c)
  | n+1,b,c => recover a n (localRule (a.testBit n) b c) b

variable {x y : Row} {j : Int} {n a r t : Nat}

private theorem backPair (h : Has (frame x 1) j n a) :
    (x j,x (j+1))=recover a n (x (j+n)) (x (j+n+1)) := by
  induction n with
  | zero => simp [recover]
  | succ n ih =>
    have z := h n (by omega)
    rw [tick] at z
    rw [recover,z,show j+↑(n+1:Nat)=j+↑n+1 by omega,
      show j+↑n+1+1=j+↑n+2 by omega,cancel]
    exact ih (fun i hi => h i (by omega))

set_option maxRecDepth 12000 in
private theorem syncCheck (i : Fin 46) (b c : Bool) :
    recover (tile (i.val+1)) 16 b c=((tile i.val).testBit 0,(tile i.val).testBit 1) := by
  decide +revert +kernel

private theorem restored (h : Has (frame x 1) j 562 (tile (r+1))) :
    (x j,x (j+1))=((tile r).testBit 0,(tile r).testBit 1) := by
  have small : Has (frame x 1) j 16 (tile (r+1)) := fun i hi => h i (by omega)
  rw [backPair small]
  have u := syncCheck ⟨r%46,Nat.mod_lt _ (by decide)⟩ (x (j+16)) (x (j+16+1))
  simpa only [tile,Nat.mod_mod,Nat.mod_add_mod] using u

theorem Track.replace (h : Track x j r) (low : Below y x j) : Track y j r := by
  apply Track.of_road
  intro i hi
  exact (low i hi).trans (h.read i hi)

theorem Track.previous (h : Track (frame x 1) j r) : Track x (j-562) (r+35) := by
  let z : Row := fun k =>
    if k<j then road (r+45) (k-j) else (rail (3+(r+45))).testBit (k-j).toNat
  have a : Track z j (r+45) := by
    apply Track.of_road
    intro k hk
    simp [z,hk]
  have u : Has z j 2 (rail (3+(r+45))) := by
    intro i hi
    simp [z,show ¬j+↑i<j by omega,show (j+↑i-j).toNat=i by omega]
  have b := a.tick u
  have c := h.align (s:=(r+45)+1) (by omega)
  have e := c 0
  have d := b 0
  rw [show slot j 0=j-562 by unfold slot;omega,Nat.mul_zero,Nat.add_zero] at e d
  have eq := (restored e).trans (restored d).symm
  have same : Below (frame x 1) (frame z 1) (j-562) := by
    intro i hi
    exact (c.read i (by omega)).trans (b.read i (by omega)).symm
  have low := same.back (congrArg Prod.fst eq) (congrArg Prod.snd eq)
  exact (a.rest.replace low).align (by omega)

theorem Track.rewind (h : Track (frame x t) j r) :
    Track x (j-562*↑t) (r+35*t) := by
  induction t generalizing j r with
  | zero =>
    rw [origin] at h
    simpa only [Int.natCast_zero,Int.mul_zero,Int.sub_zero,Nat.mul_zero,Nat.add_zero] using h
  | succ t ih =>
    rw [add] at h
    rw [show j-562*↑(t+1:Nat)=j-562-562*↑t by omega,show r+35*(t+1)=r+35+35*t by omega]
    exact ih h.previous

theorem Track.skip (h : Track x j r) (n : Nat) :
    Track x (j-562*↑n) (r+36*n) := by
  induction n with
  | zero =>
    simpa only [Int.natCast_zero,Int.mul_zero,Int.sub_zero,Nat.mul_zero,Nat.add_zero] using h
  | succ n ih =>
    rw [show j-562*↑(n+1:Nat)=j-562*↑n-562 by omega,show r+36*(n+1)=r+36*n+36 by omega]
    exact ih.rest

end Rule30.Quad.Glider.Courier
