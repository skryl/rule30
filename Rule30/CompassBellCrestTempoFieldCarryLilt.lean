import Rule30.CompassBellCrestTempoFieldCarryTapSolo

/-! A finite certificate for the primer at the live selector.
Check every injected pair, the gate mask and the next eleven Field packets.
These observations account for all 2310 initially unknown western bits. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Lilt
open Pulse (Word)
open Recur
open Choral


open Rule30.HiddenTile.Difference.Pivot.Tempo.Field (packet)

def pad (b : Bool) : Nat :=
  if b then 0xc9da445e7345ef2e111d807dd72e8c8a9a6e0706c74be94279e63692861c0200e8771afc4a9708fe7384f694e3ca70c35065f9776beb5a9f022bdabef79161849ea18c4a51527f36e638a01a631014b6581b2806325a876a0c9a38409d4e53e5b6acc0723e37327a39ae2880c6988faa909ac2dc811e1861a17d79718e588199446931eb5295a6962fd694ae3aa420df4113e2331c0e242d1509d1f9d7bba665ccc61001f98cf08fed8c379f33f998a54cba16733e1c2b1ee35402db0ae185de84fd5789dd6f95e155fcd889497fd7a4e6a7db59728a0acf726bcf29071be497e96b2bfc4cc4b686bf532e3a3c7b00f811fcba0183d135824b7c641c1ce748d292e032a8c0cbc45b340f5c920be7757197d47bfa420759bc929517dbc8b3661385c2fb4dfa6ecf355c467
  else 0xc9da445e7345ef2e111d807dd72e8c8a9a6e0706c74be94279e63692861c0200e8771afc4a9708fe7384f694e3ca70c35065f9776beb5a9f022bdabef79161849ea18c4a51527f36e638a01a631014b6581b2806325a876a0c9a38409d4e53e5b6acc0723e37327a39ae2880c6988faa909ac2dc811e1861a17d79718e588199446931eb5295a6962fd694ae3aa420df4113e2331c0e242d1509d1f9d7bba665ccc61001f98cf08fed8c379f33f998a54cba16733e1c2b1ee35402db0ae185de84fd5789dd6f95e0d50050d5d25a0758def48bfa966b2886fd17e2454c60eb065d2518032cf90a0a73c8d45aa9a43323b0e153ba17949612148fa0d647feede633837f27a3461ddfc0786c01639a7423e768023a1f61a034b43e1dea52c3e8eb3fe423e1b76d2568f8538
def history (b : Bool) : Nat :=
  if b then 0xc29b96604241e937011b85123667ce32858c417e682d844fa858f82be67bd88b418f041f84a57c57863be4d9e54858c78260c50da702fc85fe158b776741f777ee457b27b926fa8dfae4edd079a025f1ad56a8eb05a98cc39d7cb93145f25b423434526afe093288d914d64016dff6d87fa2bde40e6e7ecf92f9d144397946f88b775a9827df5c78aae
  else 0xc29bbc44e881c81113efe27847dab83ea5f7ebdb5328e68ccf8506ee5e8579019bad05898388354011598e27043a82a53f7d92164a1ed24c3d4343ad3dca83ae7e52fd023504fee1200e596957c9abaed19a18c2d50f3df5ea8513450d1ff0978785526afe093288d914d64016dff6d87fa2bde40e6e7ecf92f9d144397946f88b775a9827df5c78aae
def key := 0x5e5
def cut (v i k : Nat) := (v >>> i)%2^k

def inspect (b : Bool) (i v : Nat) : Bool :=
  if i<1100 then
    decide (cut v (2308-2*i) 2=((primer b).testBit i).toNat) &&
      decide (v.testBit (1104-i)=(history b).testBit i)
  else
    (if i=1100 then decide (cut v 99 11=mask 9 b) else true) &&
      (if (i-1100)%8=0 ∧ i≤1180 then
        decide (cut v (90-9*((i-1100)/8)) 9=packet) else true)

def scan (b : Bool) (v : Nat) (s : Bool) (t : Nat) : Nat → Nat × Bool
  | 0 => (v,s)
  | n+1 => match scan b v s t n with
    | (u,g) => (Rule30.HiddenTile.tick u,g && inspect b (t+n) u)

def groups (b : Bool) : Nat → Nat × Bool
  | 0 => (pad b,true)
  | n+1 => match groups b n with
    | (v,s) => scan b v s (20*n) 20

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 18000 in
theorem checked (b : Bool) : (groups b 60).2=true := by
  cases b <;> decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem upper (b : Bool) :
    cut (pad b) 2310 80=(slow true).bits%2^80 := by
  have l : (slow true).bits%2^80=0x327691179cd17bcb8447 := by decide +kernel
  rw [l]
  cases b <;> decide +kernel

set_option maxRecDepth 4000 in
theorem absent (b : Bool) : ∀i : Fin 784,cut (history b) (306+i.val) 11≠key := by
  cases b <;> decide +kernel

theorem shared (b : Bool) :
    cut (history b) 1090 10=cut (history false) 1090 10 := by
  cases b <;> decide +kernel

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Lilt
