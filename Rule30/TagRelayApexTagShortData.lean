import Rule30.TagRelayApexTagRun
import Rule30.ForwardLoomBraidBell110DockControl

/-! Short vertical detector for the three-appendant program. These finite strips and sample sequences are checked against Rule 30 below. -/
namespace Rule30.TagRelay.Apex.Tag.Short
open HiddenTile
open Holly.Home.Sixteen (Nibble Ready)
open Ruler (frame)
open Fir (view)
open Packet (Has evolve)
open ForwardLoom.Braid.Bell110Dock.Cert (fenced fence probe)
set_option maxRecDepth 16000
set_option maxHeartbeats 80000000

def found (x : Row) (t : Nat) :=
  ∀r : Nat,r<11 → run x (t+r) sensor=(0x539:Nat).testBit r

def inbound : Nat := 0x5e85539104967f9adb1a209dfcefb4db8e467c1dbce768bca09b8a576b780825053937bb739b0cb2c32e0686fb5fcd2618c31d1d387bdc6f9268bcd3732b2879a5619dc4855ffa9fa3d604a03975ad78a7d0512ba0edcdaee6fa4bcc459f8949c7b542e070a720ab1fa780578ef8a47bbc0bef62ae26bdce7fdb1feb890b4052d250f42ed38bd832b063b11b2b97f18e34020b25719557848609f7266e7bc0d77e13b3fa2a86466f0

def receive (b : Bool) : Nat := if b then
  0x7e3cc21916a639a634f737595d126911d8c4c5011a27fc9f05e4f1bb63715f7ab0776f418052a9af96d9433c0dffa0e1d3f35063486a48d78bd69e76d883baa466ad91d2a5a48b17c3fa1d2b93e7bd5f7568c4d64d956a8a33415f59003fc046fbbdacfc0aa8461590763372819a1d6c704a6192e73b3b51bc71778b730785f4c8ecf1
  else 0x17ae98b463ed9b7e2cd73a5628d6f9e7c8e7fe58b7ba8da9971cb9d995d42c7444395f66b4f55ea944909d3605e8de47c4d10c07f867fafa22dc30bb6cc8bb21547124887cdc2859e3cbf32212111b59d9c46cb71e6dd6c3e7026122400a2cdd2ee1d5cbcfe6bb24bb61cf92f6882c76640205aa8a9e77ce9499500f256578d52e82549

def lane : Nat := 0x1f6f13e955908fa37d65e359675cdea7d7a7b3c729059928a61f5d6739364eddfe5f50d247bf61731deadaa2ce418f95b1e85fa301b37e26732b572c910876f95137cb6b8ec56061c42fbbfe7e871ccec6e99a80c73c38a48b65a99b8029e391ca4a95fcf06ee4d84d8a890fd55cf41f9af224cb0227cf6af7343f31f1dd426312e6db507ceda92c5b27e681801e48bc500a69a298d9a48a69c353e27525830d11881408eeb27b6d0
def face : Nat := 0x69c4d6f3b76edc8dc319ab58324d366931509d440c530d2617388cef4dfe8817ab1f96bbaaf709
def receipt (b : Bool) : Nat := if b then
  0xc52fde8e3e073533d5f3346482eb2ccbd1280ec4a2af84bb7d086f3308c9a5ddba7f25b5b35f3c163aade442ed10ff53f6a212ab9afa3e96b4a93888ecea43602d73e45718c2946012db394381ed06629138cccd2b664a8716d53d0eec07cf245092e9001b5ec0e92e59d5b39a200b3e872662142ba3d4434f939b28e3ebd24be22b3a
  else 0xc52fde8e3e073533d5f3346482eb2ccb9443d860e21bfaa4d8dfdd73c87c3fee9372fd980823bab5f63414acd1abfd0e2119fe42f7ba291f36f597fd2bfb871d77e82e07b36bdfb9fece6b32ddd7639e844e6cc1b9fd2bd1ea8182f3e8b72eefc433d6867831a33bb6edc84ba0ddb9d1d8fb6bdc7e4519b0ab960072b4b045d0aaafb7
def finish : Nat := 0x166d3a4ac31c6a34899ac6b2967e23e53abe5447f06109ca2b36650333ab9807091f4da7551f64683bf08031e7282a665

/-- Local sample number, with ten ticks on each side for crossing words. -/
def passage (b : Bool) (t : Nat) : Bool :=
  if t<14285 then Fixed.baseline t
  else if t<15632 then lane.testBit (t-14285)
  else if t<15944 then face.testBit (t-15632)
  else if t<16992 then (receipt b).testBit (t-15944)
  else if t<17380 then finish.testBit (t-16992)
  else Fixed.baseline (t-17380)

end Rule30.TagRelay.Apex.Tag.Short
