import Rule30.PentaTollSwiftWakeThirdBlocks

/-!
Each hex group of five digits is one circular column. The two
constants list the ends of 167 equal blocks in reverse order of
propagation. Only the boundaries are supplied. Kernel reduction
checks every interior recurrence, every reset and every join.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Bell.Third.Packed
open ZeroReturn
set_option Elab.async false
set_option maxHeartbeats 40000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 4000

def high := 0xe243792afdad85d467aeb59f2dade0229837bfd3d4672d18e503bc76893df02814d0c1fb9090d35256dfe20124cd4df58f2d7679762ac24dc06808f79348d219013f71c29b33d04d6699de49009921938c75e3591221b2b36fffa4a38a7fd813908659536378fc7c7a873dabdeac9a397c22e9fa960cb589b9a10f928251f8dcb42248202e85283ad65318f19ab661a284d017b00f4a059b4e46053ace406580d9b3cdf2e67830c66ac105823cd8d17d8d61d628165a2e1f8dd03e3c64613809343937948481ff778f46680b1a92dbfe43cb35cb968e6a566791ef390845511025ededb691cce21c238e1fa6dacb99d652a05065b6496c5587e70e27890f6c95faba350422b3fc6a1080351c2e5ef31d9c1393785d427565c56f36e4377b868279cd095f0ce0c0ebbc29fc3e0517e4e92b258afbc4598f31cd2959d36faa4001c54ed1a1af1023f0d27539d4fee43af957b963c35ee921ee26c5b0bb6d5753ea0d94df406f1e7a1f6e31764197cdcbd568ebe687bf02ca12352b80ff45aaa0601b28dd5545f872ed4f0b9d8f04d14272a18988e40f6028670fca43f7f6c1bc1a505
def low := 0x320ed8bc1be3731a369ab36f9669c3579b0c83583da6a49da10baf35d282ad20061a9357c2750e999c82adb1e3b3a8b483f11b81498bc6daf82f4dc9833a4cc2317db3523ff4194bd7a5ecb25bdc243c83964b17b45962379ec35dce5a562595caa54c695522b0e3dc3d6d60c41de265178d2bcc9ec9da4c35993d1e3db67bed86a332957881785c5dd96573e0836d37c188c8ca2827eb68005c3af379d74d49385df6515da8a9c8d8d0ac034d5824fb7d5872bf351f7a830b7d0d04861575bb548d9121777e1e95948cbb7f62929b19961f7526010b7c724eedfdec577e7d4059f8b269133ff6175e5fb157cf6aeba32626512658f5ef0a2cbc44bb1abc2d5a2ae9178153537bc4883ec2bbbefcb97e5a60f29531fd159ced4d8d566da58163f8f44abe5c1de0c5b90c94b4a2af6879c4534f161d2ca6237b69062844bb0f0db23b9df07e60a614d95f528bf468f1469ea2d1fd1b64e2e7ddd21d17ea5df80532f320a10ba53e9e4272b9e1929de55f64e97d259f85963ab80bca04f2367860dbe392311c3bc5fd0a8c0b9d246e8398ffa6d2b5147e2bb76c55d679ed682000000

def west := high >>> 20
def east := (low >>> 20)|||(1006632 <<< 3320)

theorem checked : reverse high low 5044=(west,east) := by decide +kernel

theorem join (k : Nat) (l : k<166) : pair west east k=pair high low (k+1) := by
  refine Prod.ext (Word.ext fun t => ?_) (Word.ext fun t => ?_)
  · change (cell west k).bit t=(cell high (k+1)).bit t
    rw [read,read,west,Nat.testBit_shiftRight,show 20+(20*k+t%20)=20*(k+1)+t%20 by omega]
  change (cell east k).bit t=(cell low (k+1)).bit t
  rw [read,read,east,Nat.testBit_or,Nat.testBit_shiftRight,Nat.testBit_shiftLeft,
    show 20+(20*k+t%20)=20*(k+1)+t%20 by omega]
  simp [show ¬3320≤20*k+t%20 by omega]

theorem start : pair west east 166=(nil 20,lane 20 1006632) := by
  have h : ∀ i : Fin 20, (cell west 166).bit i.val=false ∧
      (cell east 166).bit i.val=(lane 20 1006632).bit i.val := by decide +kernel
  exact Prod.ext (Word.small (by decide) fun t l => (h ⟨t,l⟩).1)
    (Word.small (by decide) fun t l => (h ⟨t,l⟩).2)

theorem finish : pair high low 0=(lane 20 107781,nil 20) := by
  have h : ∀ i : Fin 20, (cell high 0).bit i.val=(lane 20 107781).bit i.val ∧
      (cell low 0).bit i.val=false := by decide +kernel
  exact Prod.ext (Word.small (by decide) fun t l => (h ⟨t,l⟩).1)
    (Word.small (by decide) fun t l => (h ⟨t,l⟩).2)

theorem crossing : Cross (nil 20,lane 20 1006632) (lane 20 107781,nil 20) 842348 := by
  rw [←start,←finish]
  exact concatenate _ _ (fun _ l => block checked (by decide +kernel) l) join

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Bell.Third.Packed
