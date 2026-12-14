import Rule30.Quad.DuplexShield

/-! The unused supply is periodic outside a 2,779-ray interval.
It gives another copy of itself after eleven ticks with the command
moved down eighteen rays. No boundary data need to be injected. -/
namespace Rule30.Quad.Duplex
open Ruler Packet Plan.Packed Glider
open Glider.Courier (Below)

def idle : Op := ⟨6,false⟩

def tile : Nat := 0x7d5ee4b1c444d01e4e07c3d69f24b66570ebb0e76516f2320e79c2fffe298c205423f9a6eef5823f3086452e1ff93bd192899393db21f5f138e6600036ed670d6740eba2214c741d9cbede3200fc85afedefcfc49f2141bcd3bb00052253995396128b773769624e782435f0107cca02420706fe1f362875c89800df7dcef5cf33ed911d12f37f38c7e541838877b07e7098a0321d36c947dec014104721471dc24fba5be1d01cd683d62c4dc90988399edb05f25d27f6842603638e9f369a467f08bc832582752c45366f47f9edc4ee2498c1fc5f812ce7b0534d2e1d2ebeb819d87c5fcc795e6edd3a1680e246f237fed6206c0c3e73898dd75e325e2828c2e4c86c0768f43a245cb32c137ea1f50025370a616439cded451435fc36c6d663f7ca6092d164b7ec79de63d02b215807dd19bb33e4e74256db65406526a53b4107bb1fe5b3f90268e43b45869f34c0845ae89dc3f3967d2493d60bd

def wall (j i : Int) := tile.testBit ((i-j)%2779).toNat

def phase (t : Nat) := evolve (join 1 2779 tile tile) t

def supply : Nat :=
  0x1b9e93540771dcf61c8181eb4f925b32b875d873b28b7919073ce17fff14c6102a11fcd3777ac11f984322970ffc9de8c944c9c9ed90faf89c7330001b76b386b3a075d110a63a0ece5f6f19007e42d7f6f7e7e24f90a0de69dd80029129cca9cb0945bb9bb4b1273c121af8083e65012103837f0f9b143ae44c006fbee77ae799f6c88e8979bf9c63f2a0c1c43bd83f384c50190e9b64a3ef600a082390a38ee127dd2df0e80e6b41eb1626e484c41ccf6d82f92e93fb421301b1c74f9b4d233f845e4192c13a96229b37a3fcf6e277124c60fe2fc09673d829a6970e975f5c0cec3e2fe63caf376e9d0b407123791bff6b1036061f39c4c6ebaf192f14146172643603b47a1d122e599609bf50fa80129b8530b21ce6f6a28a1afe1b636b31fbe5304968b25bf63cef31e81590ac03ee8cdd99f273a12b6db2a03293529da083dd8ff2d9fc8134721da2c34f9a60422d744ee1f9cb3e9249eb05efd5ee4b1c444d01e4e07c3d69f24b66570ebb0e76516f2320e79c2fffe298c205423f9a6eef5823f3086452e1ff93bd192899393db21f5f138e6600036ed670d6740eba2214c741d9cbede3200fc85afedefcfc49f2141bcd3bb00052253995396128b773769624e782435f0107cca02420706fe1f362875c89800df7dcef5cf33ed911d12f37f38c7e541838877b07e7098a0321d36c947dec014104721471dc24fba5be1d01cd683d62c4dc90988399edb05f25d27f6842603638e9f369a467f08bc832582752c45366f47f9edc4ee2498c1fc5f812ce7b0534d2e1d2ebeb819d87c5fcc795e6edd3a1680e246f237fed6206c0c3e73898dd75e325e2828c2e4c86c0768f43a245cb32c137ea1f50025370a616439cded451435fc36c6d663f7ca6092d164b7ec79de63d02b215807dd19bb33e4e74256db65406526a53b4107bb1fe5b3f90268e43b45869f34c0845ae89dc3f3967d2493d60bd

/-- The four dummy high bits are used only for the stock calculation. -/
def stock (j : Int) : Row := fun i =>
  if i<j-5558 then wall j i else (join 1 5558 supply 14).testBit (i-(j-5558)).toNat

variable {i j : Int} {t : Nat}

theorem wall_period (j i : Int) : wall j (i-2779)=wall j i := by
  rw [wall,wall,show (i-2779-j)%2779=(i-j)%2779 by omega]

private theorem chunk (a : (i-j)%2779=0) : Has (wall j) i 2779 tile := by
  intro k hk
  rw [wall,show ((i+↑k-j)%2779).toNat=k by omega]

theorem readPhase (a : (i-j)%2779=0) (h : t≤22) :
    Has (frame (wall j) t) i 2779 (phase t) :=
  Glider.after ((chunk a).append (chunk (by omega))) t (by omega)

theorem wall_pass (j : Int) : frame (wall j) 11=wall (j-18) := by
  funext k
  let i := k-(k-j)%2779
  have a : (i-j)%2779=0 := by unfold i;omega
  have b : Has (wall (j-18)) i 2779 ((join 1 2779 tile tile) >>> 18) := by
    have c := (chunk (i:=i-18) (j:=j-18) (by omega)).append (chunk (by omega))
    intro n hn
    rw [Nat.testBit_shiftRight,c _ (by omega)]
    congr 1;omega
  have e := (readPhase (t:=11) a (by decide)).replace (Nat.le_refl _)
    (b:=join 1 2779 tile tile >>> 18) (by decide +kernel)
  have ok : (k-i).toNat<2779 := by unfold i;omega
  have z := (e _ ok).symm.trans (b _ ok)
  rwa [show i+↑(k-i).toNat=k by unfold i;omega] at z

theorem stockHas (j : Int) : Has (stock j) (j-5558) 5562 (join 1 5558 supply 14) := by
  intro i hi
  rw [stock,if_neg (by omega),show (j-5558+↑i-(j-5558)).toNat=i by omega]

theorem stockData (j : Int) : At (stock j) j 113129 := by
  have e : Has (stock j) (j-18) 18 ((join 1 5558 supply 14) >>> 5540) := by
    intro i hi
    rw [Nat.testBit_shiftRight,stockHas _ _ (by omega)]
    congr 1;omega
  exact e.replace (Nat.le_refl _) (by decide +kernel)

theorem stockRim (j : Int) : Has (stock j) j 4 14 := by
  have h := (Has.split (n:=5558) (m:=4) (a:=supply) (b:=14) (stockHas j)).2
  rwa [show j-5558+↑(5558:Nat)=j by omega] at h

theorem stockBelow (j : Int) : Below (stock j) (wall j) (j-2779) := by
  intro k hk
  by_cases small : k<j-5558
  · rw [stock,if_pos small]
  have a := (stockHas j).replace (m:=2779) (by decide) (b:=tile) (by decide +kernel)
  have b := chunk (i:=j-5558) (j:=j) (by omega)
  have h := (a (k-(j-5558)).toNat (by omega)).symm.trans (b _ (by omega))
  rwa [show j-5558+↑(k-(j-5558)).toNat=k by omega] at h

theorem stock_pass (j : Int) : Below (frame (stock j) 11) (stock (j-18)) (j-18) := by
  intro k hk
  by_cases small : k<j-5558
  · have far : frame (stock j) 11 k=frame (wall j) 11 k :=
      light_cone (fun i _ hi => stockBelow j i (by omega))
    rw [far,wall_pass,stockBelow _ k (by omega)]
  have a := (Glider.after (stockHas j) 11 (m:=5540) (by decide)).replace (Nat.le_refl _)
    (b:=supply >>> 18) (by decide +kernel)
  have b : Has (stock (j-18)) (j-5558) 5540 (supply >>> 18) := by
    have e := (stockHas (j-18)).replace (m:=5558) (by decide) (b:=supply) (by decide +kernel)
    intro i hi
    rw [Nat.testBit_shiftRight,e _ (by omega)]
    congr 1;omega
  have h := (a (k-(j-5558)).toNat (by omega)).symm.trans (b _ (by omega))
  rwa [show j-5558+↑(k-(j-5558)).toNat=k by omega] at h

end Rule30.Quad.Duplex
