import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatTurnPulse

/-!
Every 96 ticks, 46 eastern sites agree with the previously verified
octet table. A further five bits per case record the changing state.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Turn.Pulse
open Packet (evolve)
set_option Elab.async false
set_option maxHeartbeats 140000000
set_option maxRecDepth 60000

def roll (u : Nat) : Nat → Nat
  | 0 => u
  | k+1 => evolve (Plan.Packed.join 1 51 (roll u k) (clock (6+k))) 1 % (2^51)
def index (s : State) := s.en.toNat+2*s.lo.toNat+4*s.dir.toNat+8*s.hi.toNat
def lower := 0x4c111eec532c1067a24b2bd074393cdfe5f6a815aa3158c373984d58cbf804017835f7ef8a0929cc4adaba9e6355689023dddc9e6d5246c08525ca804f411c518eeb2b49ce7a8efac6181957eff84cc76615e210785e8b18f6afd7350cee3e681097c6da533401000148f11018c56c1b611f1c2b9dca3699c53f5c3ac78c5c3de20f538d2d010b82e154e861f60fb11d98f1a044394b598c5ddff66418f50598f69956531d2d0357852cbbc69601ca6ef99ae92e2466ce4297fdec704297c789734e8a44f39116cd5a58f5b643a9df1938cfce3d4487d0a0f872ddd5815fb35b9352f288c2f6afadfd25002fd9a86e970051e6604037d9e152bb92fd9edf9fbed0673575971a9f98e4395a5ed8c3001345cca3fe4484ee2b9f7d1d4f89882b44139eaa5ea15bc7636adbc9dc29b3c074804fb63a0d8b735e310bd0c493652d8657f1e54d72fe01134d4562a29331445b17ec761c72456baf569cf10808b79c3bb148749b994ff0e38a18e525c8b92214dacb1afbfcc5a5c5e05d80304c6c25f872dddedf3ef78c6199e3cf7947b4f6bd9c0a47691d39c3b4e0f39faedcff12d665c7096b6ca984bb020086258352114a674dd40977e335beb3efad5f96d3284949a1c6e4c434b0c8d48926565e023ee8b8015dbe124753108414a6cd7b574dcc489faee1f67df5e3d8566894ea340a70da87e7fbbe54d34a2ff4ed4e52a41cad5d74d52c2e95c37b01aaf4aded43a00b9592830acd6b9758b93b03e53559691db82d7f04a34b9ceb4b769cca963375f8966f41895c76c23271dc05af8827bafd7fda65646bd36879cbe90a6219e6fd48018d57444c1e6c2b5666987b92cc3cb98ed759bfdba9a90d3a473aefac59e3935e178c25f721b01c96398008792d4575421e54f77c44530e6872245277266a239264bd1dd7a7e62c34a273484752900f484fd90c4368b1d6e7c819aded4298aa1a425d2a80a7fcd4dc7dd667c8c7354ea147030cd5afe369594a5b86b8d69c385fade8c8e66e57f2945956c908728edf771c6a1f60528742fb5b7611842040b3009ce46459719b3d23dfdab2b8cd7d4cbee6841e2d662e5bcf3d852a8aa3446c40fe4da199b9f9e254bd6a51ce4d5bd76c5ae581b9fedb46d73c254147010db3848685eb66bb8a6d0f2c24dec6b6f5ae60c6b6cfcb63caab4cb18192ec521ae53262a19d09bceec67f5403f1a8ba6259f4891da3dfb25ab09846d7a7efeda121279bb8eab60813f6e4613f9bf1d69a9abf8e5bbeb69277b1549f588f1cc531184e5ce20851554882f606946a0a973f0dcba880695497bfa21cb1dfe66b28cb4dfd21f1d0f0a147f42a89aa7b1c218ff1ccd175a9a75fb3f5c953f64303c9646ae083b5655355fcf23d7a077b2b7794b3188c969479a1cc5593db5f74c2825af5a1e9b160045eea12b9ec4184cda24d0411442e357c53d59ccfbad684238967ee7105a4729c944857ed3c3181a464d297eccc7b33de27d78d4a64eb943f2308c4350773190877c9f50135f3b19fbbadbddbb7db6a59cd80cea6d4b091c09699a27756402e6c99091fae96665b52949087c53947c9ed40ddbe65d775b7f35c7760d6fab02b78989763dab616c3ce0efcaf5ed68514ef4df0f4246c85475a09e8e429cc4be21b11b38b48ddefb650fb2b87c43d1b799999253d14276a94a95bf2bdc2d423f1d99e2d510d7d7e8022f5fd0ded98a39bf53dcae145639178fdeae148729dc7f50a1109764c0e0ee80a5e2488ffb3c47ea90af651fdcb2d88057857becea41bf3177f1fce357300b85e86bda1003b3dc1544a5c44735d
def trace (s : State) (k : Nat) :=
  32*((Guard.Octet.upper >>> (48*k+2))%2^46)+((lower >>> (5*(129*index s+k)))%32)

theorem edges (s : State) : trace s 0=s.seed ∧ trace s 128=s.write.seed := by
  rcases s with ⟨p,b,d,a⟩
  revert p b d a
  decide +kernel

private theorem roll0 : ∀d a : Bool,∀k : Fin 128,
    let s : State := ⟨false,false,d,a⟩
    roll (trace s k.val) 96=trace s (k.val+1) := by decide +kernel

private theorem roll1 : ∀d a : Bool,∀k : Fin 128,
    let s : State := ⟨true,false,d,a⟩
    roll (trace s k.val) 96=trace s (k.val+1) := by decide +kernel

private theorem roll2 : ∀d a : Bool,∀k : Fin 128,
    let s : State := ⟨false,true,d,a⟩
    roll (trace s k.val) 96=trace s (k.val+1) := by decide +kernel

private theorem roll3 : ∀d a : Bool,∀k : Fin 128,
    let s : State := ⟨true,true,d,a⟩
    roll (trace s k.val) 96=trace s (k.val+1) := by decide +kernel

theorem returns (s : State) (k : Fin 128) : roll (trace s k.val) 96=trace s (k.val+1) := by
  rcases s with ⟨p,b,d,a⟩
  cases p <;> cases b
  · exact roll0 d a k
  · exact roll2 d a k
  · exact roll1 d a k
  · exact roll3 d a k

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Turn.Pulse
