import Rule30.HiddenTileFirEntries

/-! One moving signal acquires a known eastern strip. The first bit
of that signal is the sole data input. The two following words are
the outputs of the same fixed 5491-tick local check. -/
namespace Rule30.HiddenTile.Pine
open Turn (Prefix grow)

def tone (t : Nat) := (0x1654f:Nat).testBit (t%17)
def rise (u : Prefix) (d : Bool) := grow (u.1+2,4*u.2+d.toNat)
def tickN (u : Prefix) (t : Nat) : Nat → Prefix
  | 0 => u
  | n+1 => rise (tickN u t n) (tone (t+n))

def train (s : Bool) : Nat → Prefix
  | 0 => (1,s.toNat)
  | n+1 => match train s n with | (k,v) => tickN (k,v) (17*n) 17

def pulse (s : Bool) := if s then 0x39704a04842ac1b3f1542a5b7a9c864deb7d44bf8bab8b41a65e04366ba8564080a27b74783d5b5d3da591738a6e06d9985dc66b6d6b21442a33a57cf3528cb3425681b02107cc86c034a2e81b290bda70bfce7957ef2304336e540caa5a3c33bf07b5b4c680e65094e31de284608587f1399f93244f7951494e5fc3a8461ad0e1eda1ac8c4d579d1861c99b1e378d2005b88154bdb56ea3579bacdd8d1b7f8f7c180c4aff34795d3a746fd7582e5b560e68e3e1f359e2f53e3bdc94ff47b627b4947c19279397dcce6bd1bb2d66105211c3fb0aca7f27bf21c39795415622d37344b8c7ec3b11a31fa0af22dc8112d6e2d3d671eccb485a732077a7dba73d6a84846de22c38fafa859ab4b6bd53242b815b5637812cc070ef99bca0147ce61d75edbde1ac795218aec545510e5dbd20f2cff2ac5f3e61844ff6de9edb4df2e699c648788327691179cd17bcb8447 else 0x2aef361dbae9a1b7a3a2a12f28d8182daf8c6919c6438a6938f248cb8c421da82798fcfcec9196de98c3496165f19f7b0861020f0e44544c465623394e0af319efe0f0006902444f51c5130a635ed121232bb1b76fe1d9461251402504ce637439b6ba602b1e1882cf433ae73075e5323844a8df79d97707236a4303ec503b0b634f64045beec26cfcfe5b7ecfef6f332ddf7c7fdf399b6518dd7b7984333f4e03b2aef3d4c04d9a886c7bd0ac8130b91813ddf434fc63de5316cdbc05fb4444aa92d3c1f011cc00606f4ec6119ce27e54b3452e91d3d51f2474deda380dd3f72da671ec1b5aa44a401c7b3a4b846f60932363872ba54b50396d7ec5a80f7f62059f8820922dc1559f280e5f9da185eab336368d9a7ad7b8bc0ebff2812ad1f492d41a4b871b1677fe229b25f138595bfa9a140ea79e8e146ebe0cc2a9fdc0e52a181f311e032ceb2e019e594180a

set_option exponentiation.threshold 5000 in
set_option maxHeartbeats 24000000 in
set_option maxRecDepth 20000 in
theorem verified : ∀s,2675≤(train s 323).1 ∧
    (train s 323).2%2^2675=pulse s := by
  decide +kernel

end Rule30.HiddenTile.Pine
