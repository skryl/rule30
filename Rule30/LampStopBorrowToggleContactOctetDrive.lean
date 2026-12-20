import Rule30.LampStopBorrowToggleContactOctetCells

/-!
The generated three-bit register q selects one of four different
updates on the two cells immediately to its west. The new q and
the rewritten two-bit value enter the next selection together.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Guard.Octet.Pair
open Packet (Has agree evolve)
open Weighted (chunk)
set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 12000

abbrev Acc := Fin 4

inductive Op where
  | hold
  | high
  | both
  | dec
deriving DecidableEq

def command (q : Data) : Op :=
  ([.high,.both,.dec,.both,.hold,.high,.dec,.high] : List Op)[q.val]?.getD .hold

def act (o : Op) (s : Acc) : Acc :=
  match o with
  | .hold => s
  | .high => s+2
  | .both => ⟨3-s.val,by omega⟩
  | .dec => s+3

def execute (q : Data) (s : Acc) := act (command q) s
def address (q : Data) (s : Acc) := 4*q.val+s.val
def code (q : Data) (s : Acc) := 4*Octet.code true true q+
  ((0xc9c9639c9c9c63c9 >>> (2*address q s))%4)

def output (b : Bool) (q : Data) (s : Acc) :=
  4*Octet.output b true q+2*(s.val%2)+s.val/2

def pack (q : Data) (s : Acc) (l v : Bool) :=
  Plan.Packed.join 1 55 (code q s) (Parity.phase l v)
def roll (x : Nat) : Nat → Nat
  | 0 => x
  | k+1 => evolve (Plan.Packed.join 1 55 (roll x k) (clock (6+k))) 1 % (2^55)

theorem receive : ∀l v : Bool,∀q : Data,∀s : Acc,
    let u := chunk 71 (pack q s l v) 14
    7≤u.1 ∧ agree 7 u.2 (output (Stride.output true l v) q s)=true := by decide +kernel

-- At each of the 129 boundaries the upper 53 rays are the original Octet.
def lower := 0xfbbb890004af64477ff45db4ff16dea6ebce7fd4414a490aeee4b3187f83106ec4541dbafbd432bb2043bcd6c13e1c164159711afae979bd4543d33cf51b6ff54aeeedc5551fa31122aa108e1aa438bf3be9b2a81141f1c5fbbb1e64d2ad6453b910148efae8167ee7516e983946b4943140c244fafbc2ce810168669a04e3aa01bb22d630607d9964d6e6f308b3bbccc5c9ebdf79469cc81e54474d16fa87a6cdc0721f67e2f4d9b3df174229d304598b9c955d70fb4cdcb82fba3dfb045a570ccee7783653528cc3183b3a65de6ee99909cbe8a2c13c99d4b01121843afd2f39895274a32b7a18ce68a42177c86510cdec9c00825ae1989ed7aef68ae510f02599abafbbf673d33193572b7fb9dd2614bfc9d8746b62d514c4e0aec1f21358e01b54451457734b769b7e20610089b77f804888a2a5661fff9e97c04a976b3983a82fefaeea3268664c6027e2aec887341ea9c8d213e37804191b5fb94a7460db54e01104102261e23ce2b753455dce22ad51dddf7f0334aaacbc2951fc23e6cd6fd7c13f72929f6f1f894a2ced0fa7599a0d033ec24d2701603ebc7359734eecbd458bb0221b0c256c58e834c5fc062ccc69fe754f79a36eb7e151f33cb2290491ef9946a27c7ca3a4adc1f79b85af20ccf58566b97187254356be9260c261bb9e810dee5774e5970390dbd6190a95379993cab201a2cf63be2b404a669e77c51c4bac7c6b10700749bf1d32ea5c5202a241993a0fa20de62e0a5aa226cdec044a2e71a5a03be6fb2d846db3043caf7e533bd9b529066c9330696956734c81ebe920729293e4525521cea4867bf090757f714cc6f5af758b37b5f0ff77398b9511f7b24f0f56eb3ae78d138e65169fa2b066e8ce07c5339c6653c3c032619d4bebc7527c9f01e942cf216ebdf29885914cb5252ab64ed1ae71afea40d3959ce7f615980b897ad0bb4923e4459608df8facc7e3f0437c1ec53680142f8e4e8987477ed8bd5ca54bc179a743be8a7cdd0c419e0707fe31b84fb24fabf1586c0c9b2a340cd5edc2f85ee1c76b110c35d8adaf992b6a516294b9063d5417adb1bdcd2122b8de802c7f62926420fec85f753b0b75839bd1091cf8b3d0e50680ec38aa4638808f4075b1220e76b7854dbc37f02c239e1c5bf8b981934a93fb0f94e5d07a61cf987ee792a37c73175ab9d0a206e5e20d6ce845c49ade685b053d5b96dff136dd5da1520e4775b23e2d018e962a57976cb490eadecd4c61fc6ae5ac1b0852f349acd2bbf10c1da13072a9113e12dfd3491376f27cdbc8de403343343fe1c9c6573f9797c7bcf9d7e7e201fef53b494b3dbe7756218c0ddd7aa23f23f117989f6f705b5b0a45948f46527fc446b478a861c4623a7298e9d8b156616616ab49c93026ac2c292e9ac82b2b754aba06e1c1e68eb220374d958882ff76a76a442cdca3a250e0e5
def track (q : Data) (s : Acc) (k : Nat) :=
  4*Octet.track true true q k+((lower >>> (2*(129*address q s+k)))%4)

theorem aligned : ∀q : Data, ∀s : Acc,
    track q s 0=code q s ∧ track q s 128=code (q+3) (execute q s) := by
  decide +kernel

private theorem clocks0 : ∀s : Acc, ∀k : Fin 128,
    roll (track 0 s k.val) 96=track 0 s (k.val+1) := by
  decide +kernel

private theorem clocks1 : ∀s : Acc, ∀k : Fin 128,
    roll (track 1 s k.val) 96=track 1 s (k.val+1) := by
  decide +kernel

private theorem clocks2 : ∀s : Acc, ∀k : Fin 128,
    roll (track 2 s k.val) 96=track 2 s (k.val+1) := by
  decide +kernel

private theorem clocks3 : ∀s : Acc, ∀k : Fin 128,
    roll (track 3 s k.val) 96=track 3 s (k.val+1) := by
  decide +kernel

private theorem clocks4 : ∀s : Acc, ∀k : Fin 128,
    roll (track 4 s k.val) 96=track 4 s (k.val+1) := by
  decide +kernel

private theorem clocks5 : ∀s : Acc, ∀k : Fin 128,
    roll (track 5 s k.val) 96=track 5 s (k.val+1) := by
  decide +kernel

private theorem clocks6 : ∀s : Acc, ∀k : Fin 128,
    roll (track 6 s k.val) 96=track 6 s (k.val+1) := by
  decide +kernel

private theorem clocks7 : ∀s : Acc, ∀k : Fin 128,
    roll (track 7 s k.val) 96=track 7 s (k.val+1) := by
  decide +kernel

theorem clocks (q : Data) (s : Acc) (k : Fin 128) :
    roll (track q s k.val) 96=track q s (k.val+1) := by
  rcases q with ⟨q,l⟩
  have r : q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 ∨ q=5 ∨ q=6 ∨ q=7 := by omega
  rcases r with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact clocks0 s k
  · exact clocks1 s k
  · exact clocks2 s k
  · exact clocks3 s k
  · exact clocks4 s k
  · exact clocks5 s k
  · exact clocks6 s k
  · exact clocks7 s k

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Guard.Octet.Pair
