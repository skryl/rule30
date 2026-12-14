import Rule30.Quad.GliderTableLoop

/-! A fixed left background. Rewind by at most one tile per tick.
Twenty-five outputs of a waiting tile suffice to determine its
first two inputs even when both outside bits are unknown. -/
namespace Rule30.Quad.Glider.Table
open Packet Ruler
open Courier (Below)

def road (r : Nat) (u : Nat → Bool) (j : Int) :=
  let i := (-1-j).toNat/2753
  (tile (u i) (r+2*i)).testBit (j-slot 0 i).toNat

def left := road 0 alternating

variable {x y : Row} {j : Int} {r t : Nat} {u : Nat → Bool} {d : Bool}

theorem Tape.of_road (h : ∀ k<j,x k=road r u (k-j)) : Tape x j r u := by
  intro i a ha
  rw [h _ (by unfold slot;omega),road,
    show (-1-(slot j i+↑a-j)).toNat/2753=i by unfold slot;omega]
  rw [show (slot j i+↑a-j-slot 0 i).toNat=a by unfold slot;omega]

theorem Tape.read (h : Tape x j r u) (k : Int) (hk : k<j) : x k=road r u (k-j) := by
  let i := (-1-(k-j)).toNat/2753
  have a : (k-j-slot 0 i).toNat<2753 := by unfold slot i;omega
  have y := h i _ a
  rw [show slot j i+↑(k-j-slot 0 i).toNat=k by unfold slot i;omega] at y
  exact y.symm

theorem left_period (j : Int) (h : j<0) : left (j-126638)=left j := by
  let i := (-1-j).toNat/2753
  have step : (-1-(j-126638)).toNat/2753=i+46 := by unfold i;omega
  rw [left,road,road,step,show alternating (i+46)=alternating i by
    unfold alternating;rw [show (i+46)%2=i%2 by omega]]
  rw [tile_eq (alternating i) (r:=0+2*(i+46)) (s:=0+2*i) (by omega),
    show j-126638-slot 0 (i+46)=j-slot 0 i by unfold slot;omega]

private def recover (a : Nat) : Nat → Bool → Bool → Bool × Bool
  | 0,b,c => (b,c)
  | k+1,b,c => recover a k (localRule (a.testBit k) b c) b

private theorem backPair {n a : Nat} (h : Has (frame x 1) j n a) :
    (x j,x (j+1))=recover a n (x (j+n)) (x (j+n+1)) := by
  induction n with
  | zero => simp [recover]
  | succ n ih =>
    have e := h n (by omega)
    rw [Courier.tick] at e
    rw [recover,e,show j+↑(n+1:Nat)=j+↑n+1 by omega,
      show j+↑n+1+1=j+↑n+2 by omega,Courier.cancel]
    exact ih (fun i hi => h _ (by omega))

set_option maxRecDepth 17000 in
set_option maxHeartbeats 3000000 in
private theorem sync (d : Bool) (i : Fin 46) (b c : Bool) :
    recover (tile d (i.val+1)) 25 b c=((tile d i.val).testBit 0,(tile d i.val).testBit 1) := by
  decide +revert +kernel

private theorem restored (h : Has (frame x 1) j 2753 (tile d (r+1))) :
    (x j,x (j+1))=((tile d r).testBit 0,(tile d r).testBit 1) := by
  have a : Has (frame x 1) j 25 (tile d (r+1)) := fun i hi => h _ (by omega)
  rw [backPair a]
  have b := sync d ⟨r%46,Nat.mod_lt _ (by decide)⟩ (x (j+25)) (x (j+25+1))
  simpa only [tile,Nat.mod_mod,Nat.mod_add_mod] using b

theorem Tape.previous (h : Tape (frame x 1) j r u) : Tape x (j-2753) (r+1) (skip u 1) := by
  let z : Row := fun k =>
    if k<j then road (r+45) u (k-j) else (line (44+(r+45))).testBit (k-j).toNat
  have a : Tape z j (r+45) u := by
    apply Tape.of_road
    intro i hi
    simp [z,hi]
  have t : Has z j 2 (line (44+(r+45))) := by
    intro i hi
    simp [z,show ¬j+↑i<j by omega,show (j+↑i-j).toNat=i by omega]
  have b := a.move t
  have c := h.align (s:=(r+45)+1) (by omega)
  have e := c 0
  have f := b 0
  rw [show slot j 0=j-2753 by unfold slot;omega,Nat.mul_zero,Nat.add_zero] at e f
  have eq := (restored e).trans (restored f).symm
  have proj : Below (frame x 1) (frame z 1) (j-2753) := by
    intro k hk
    exact (c.read _ (by omega)).trans (b.read _ (by omega)).symm
  have g := proj.back (congrArg Prod.fst eq) (congrArg Prod.snd eq)
  exact (a.rest.keep g).align (by omega)

theorem skip_zero (u : Nat → Bool) : skip u 0=u := by
  funext i;rw [skip,Nat.zero_add]

theorem Tape.rewind (h : Tape (frame x t) j r u) :
    Tape x (j-2753*↑t) (r+t) (skip u t) := by
  induction t generalizing j r u with
  | zero =>
    rw [origin] at h
    simpa only [Int.natCast_zero,Int.mul_zero,Int.sub_zero,Nat.add_zero,skip_zero] using h
  | succ t ih =>
    rw [add] at h
    have e : skip u (t+1)=skip (skip u 1) t := by
      funext i
      rw [skip,skip,skip,show t+1+i=1+(t+i) by omega]
    rw [show j-2753*↑(t+1:Nat)=j-2753-2753*↑t by omega,show r+(t+1)=r+1+t by omega,e]
    exact ih h.previous

theorem Tape.jump (h : Tape x j r u) (n : Nat) :
    Tape x (j-2753*↑n) (r+2*n) (skip u n) := by
  induction n with
  | zero =>
    simpa only [Int.natCast_zero,Int.mul_zero,Int.sub_zero,Nat.mul_zero,Nat.add_zero,skip_zero] using h
  | succ n ih =>
    have e : skip u (n+1)=skip (skip u n) 1 := by
      funext i
      rw [skip,skip,skip,show n+1+i=n+(1+i) by omega]
    rw [show j-2753*↑(n+1:Nat)=j-2753*↑n-2753 by omega,show r+2*(n+1)=r+2*n+2 by omega,e]
    exact ih.rest

end Rule30.Quad.Glider.Table
