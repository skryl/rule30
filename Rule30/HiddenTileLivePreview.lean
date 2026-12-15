import Rule30.HiddenTileLiveCycle

/-! A small representative for each finite set of switch tests.
The lower crop cannot influence any of the displayed sites or
any bit of any of the corresponding 151-site packets. -/
namespace Rule30.HiddenTile.Live

def crop (s : Program) : Nat → Row
  | 0 => fun _ => false
  | n+1 => load s (crop (next s) n)

theorem bounded (s : Program) (n : Nat) (i : Int) (h : -151*↑n≤i) :
    crop s n i=material s i := by
  induction n generalizing i s with
  | zero =>
    rw [unfoldRow s,crop,load,paint,if_neg (by omega)]
    symm
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (small _) (Nat.pow_le_pow_right (by decide) (by omega)))
  | succ n ih =>
    rw [crop,unfoldRow s]
    apply loadEq
    intro j l
    exact ih _ _ (by omega)

def preview (m : Nat) (b : Bool) : Row := fun i =>
  if i< -151*↑m then false else if i<0 then crop supply m i else if i=0 then b else false

theorem cone (m : Nat) (b : Bool) (t : Nat) (j : Int) (l : -151*↑m≤j-↑t) :
    run (preview m b) t j=run (cycle.row [b]) t j := by
  rw [seed]
  apply light_cone
  intro i hi _
  rw [preview,if_neg (by omega),launch,bounded _ _ _ (by omega)]

theorem samples (m n : Nat) (b : Bool) (l : n<m) :
    let x := preview m b
    Strip (run x (time n)) (port n-151) 151 (packet ⟨true,true⟩) ∧
    run x (time n) (port n)=phaseBit b n ∧
    run x (time n+10) (port n-6)=phaseBit b n ∧
    run x (time n+10) (port n-5)=(!phaseBit b n) ∧
    run x (time n+10) (port n-4)=true := by
  dsimp only
  constructor
  · intro i hi
    rw [cone _ _ _ _ (by unfold time port;omega)]
    exact (state b n).ready.packet i hi
  rw [cone _ _ _ _ (by unfold time port;omega),cone _ _ _ _ (by unfold time port;omega),
    cone _ _ _ _ (by unfold time port;omega),cone _ _ _ _ (by unfold time port;omega)]
  exact cells _ _

theorem diagnostic (m n k : Nat) (b : Bool) (l : n+1+k<m) :
    let z := Register.set (run (preview m b) (time n+10)) (port n-4) false
    run z (78+time k+10) (port (n+1+k)-6)=phaseBit true k := by
  dsimp only
  rw [←(propagated b n k).2.1,altered]
  apply light_cone
  intro i hi _
  rw [Register.set,Register.set,cone _ _ _ _ (by unfold time port at *;omega)]

end Rule30.HiddenTile.Live
