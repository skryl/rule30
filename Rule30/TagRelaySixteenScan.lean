import Rule30.TagRelaySixteenWave

/-! A finite check for the prehistory of the fixed 175-site launches.
The moving window retains the simultaneous readings to the west and
the most recent seventeen readings of the original launch site. -/
namespace Rule30.TagRelay.Sixteen
open HiddenTile.Holly.Home.Four (Nibble)
open Rule30.Packet (Has agree evolve)
open Plan.Packed (join update ones)

def atRow (x : Row) (t n : Nat) :=
  ∀j : Nat,j<n → run x t (-(j:Int))=Nat.testBit 13624 (16-j)
def atSite (x : Row) (t n : Nat) :=
  ∀j : Nat,j<n → run x (t+j) 0=Nat.testBit 1022 j

private def preamble : Nat := 0x3328ace3678b2e866f0a5eb4a8eae6a71b3c5974337852f5a547573538d9e2cba19bc297ad2a3ab9a9c6cf165d0cde14bd6951d5cd4e3678b2e866f0a5eb4a8eae6a71b3c5974337852f5a547573538d9e2cba19bc297ad2a3ab9a9c6cf165d0cde14bd6951d5cd4e3678b2e866f0a5eb4a8eae6a71b3c5974337852f5a547573538d9e2cba19bc297ad2a3ab9a9c6cf165d0cde14bd6951d5cd4e3678b2e866f0a5eb4a8eae6a71b3c5974337852f5a547573538d9e2cba19bc297ad2a3ab9a9c6cf165d0cde14bd6951d5cd4e3678b2e866f0a5eb4a8eae6a71b3c5974337852f5a547573538d9e2cba19bc297ad2a3ab9a9c6cf165d0cde14bd6951d5cd4e3678b2e866f0a5eb4a8eae6a71b3c5974337852f5a547573538d9e2cba19bc297ad2a3ab9a9c6cf165d0cde14bd6951d5cd4e3678b2e866f0a5eb4a8eae6a71b3c5974337852f5a547573538d9e2cba19bc297ad
namespace ScanProof
def packed (i : Nibble) := join 1 2720 preamble (input i)
def push (v : Nat) (b : Bool) := (v >>> 1) ||| (if b then 65536 else 0)
def scan (d j a v : Nat) : Nat → Bool
  | 0 => true
  | n+1 =>
    let w := push v (a.testBit j)
    (agree 17 (a >>> (j-16)) 13624 == (j==d)) &&
    (agree 17 w 1022 == (j+16==d)) &&
    scan d (j-1) (update 1 a) w n

set_option maxRecDepth 50000
set_option maxHeartbeats 260000000

theorem passed : ∀i : Nibble,scan (2720-due i) 2720 (packed i) 0 (due i+100)=true :=
  by decide +kernel

private theorem low : ∀i : Fin 2720,preamble.testBit i.val=west (-2720+i.val) :=
  by decide +kernel

theorem start (i : Nibble) : Has (install i) (-2720) 5440 (packed i) := by
  have a : Has (install i) (-2720) 2720 preamble := by
    intro j l
    rw [(installed i).1 _ (by omega)]
    exact low ⟨j,l⟩
  have b : Has (install i) 0 2720 (input i) := by
    intro j _
    simp [install,show ¬(j:Int)<0 by omega]
  exact a.append b

end ScanProof
end Rule30.TagRelay.Sixteen
