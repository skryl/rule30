import Rule30.CenterMasks
import Rule30.Locality

/-! A period-16 clock from the ternary trace 0202001111111111.
Site a is a repeating input/output port. Its western driver is at a−1. -/
namespace Rule30.Coupler.Flute
open Center.Reverse (word short crop tail)
open Center (word_bit driven)
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
set_option Elab.async false

variable {x y : Row} {a b i j : Int} {k m n t u v : Nat}

def stripe : Nat → Nat
  | 0 => 0x1556069da732d529c53d1599499725cddb377fb5067dc119ffd28dcec51e714c5cc206a91daf1d9b1c
  | 1 => 0x15530ae4b9de55ee6dc5b4ef7ef1fc7449d100958b8463ae005ed4726da39b76c7670aafa4a1a4e9a7
  | 2 => 0x155d9a3f8e43d423a46c9721021a0696fe5b81f4d8ceb4a300c2569fa4b4e91269399aa0bfb2bf2eb8
  | 3 => 0x1544eb40d3e45674bea7f1f3872b0af203c8c2174d7297b58167d2e0bf972fbfafceeab1809e81e28d
  | 4 => 0x156f29615c3ed39782b81a1cc9e99a1f047d6731751ef094c3385e3180f1e080a0722a9ac1e2c236d4
  | 5 => 0x1521ef3346425cf0c68c2b277e2eeb218e8539db15a219f765ccc35ac11a31c1b09f6aea6236675257
  | 6 => 0x15f221dd6be7c7196ad669f9036229f2d2cdce49b4b72e113c77654a63ab5a6299e12a2bb753b95fd0
  | 7 => 0x141f7245283869af2a53ae0f85376e1e5e7473fe9791e33bc6913d7bb4a94bb6ee33eb68915c8f4059
  | 8 => 0x16211fedec4caea1ebdca310cdd12323c3969c02f0fa35c86afbc50897af7892235c292dfb47d160ce
  | 9 => 0x1373a02426f7a2b22847b5b9745bf5f464f2e606190b547caa086d9df0a10dff75466fe409685b3172
  | 10 => 0x1d1cb07e7a10b69f6ce8948f16c81416bf1e3b0b2f995687ab1ca4e419b39401156ba03e1f2cc9db1e
  | 11 => 0x5a798838b3992e1272df7d1b27c363281a34999e0ef52c8a9a7bf3e2e9cf603b528b04321e77e49a2
  | 12 => 0xcb8edc4d9cefe33f9e4105a9f86535ec2b57eee31215e7daeb881c362e7130495ed98e5f23903feb7
  | 13 => 0x78d246f4e72035c0e3e38cae0cbdd42669502235bf34384a28dc2653639bd8ff424ed3c1f4f840291
  | 14 => 0x18d5fea1739f054613434d7a31784567baf58775481d64cfb6d467bdd34e84d0167f25c62170ce06fb
  | 15 => 0xd5402b31ce18d6b3d65750b5b0ced388a14c9157c253f709256b8845d72cf583381fc6b7319730a08
  | _ => 0

def bit (t : Nat) (i : Int) := (stripe (t%16)).testBit (i%325).toNat
def clock (a : Int) (t : Nat) : Row := fun i => bit t (i-a)
def Ready (x : Row) (a : Int) := ∀i≤a,x i=bit 0 (i-a)
def driver : Nat := 0x47ff

theorem same (w : t%16=u%16) (h : i%325=j%325) : bit t i=bit u j := by
  rw [bit,bit,w,h]

set_option maxHeartbeats 8500000 in
private theorem table : ∀t : Fin 16,∀j : Fin 325,localRule (bit t.val (j.val-1))
    (bit t.val j.val) (bit t.val (j.val+1))=bit (t.val+1) j.val := by decide +kernel

theorem tick (t : Nat) (i : Int) :
    localRule (bit t (i-1)) (bit t i) (bit t (i+1))=bit (t+1) i := by
  let j : Fin 325 := ⟨(i%325).toNat,by omega⟩
  let q : Fin 16 := ⟨t%16,by omega⟩
  have d : (j.val:Int)=i%325 := by unfold j;simp;omega
  have l : q.val=t%16 := rfl
  rw [same (t:=t) (u:=q.val) (i:=i-1) (j:=j.val-1) (by omega) (by omega),
    same (t:=t) (u:=q.val) (i:=i) (j:=j.val) (by omega) (by omega),
    same (t:=t) (u:=q.val) (i:=i+1) (j:=j.val+1) (by omega) (by omega),
    same (t:=t+1) (u:=q.val+1) (i:=i) (j:=j.val) (by omega) (by omega)]
  exact table q j

theorem next (a : Int) (t : Nat) : step (clock a t)=clock a (t+1) := by
  funext i
  simp only [step,clock]
  rw [show i-1-a=i-a-1 by omega,show i+1-a=i-a+1 by omega,tick]

theorem orbit (a : Int) (t : Nat) : run (clock a 0) t=clock a t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [run,ih,next]

theorem period (a : Int) (t : Nat) : clock a (t+16)=clock a t := by
  funext i
  exact same (by omega) rfl

theorem pure (a : Int) : Ready (clock a 0) a := fun _ _ => rfl

theorem drive (a : Int) (t : Nat) : clock a t (a-1)=driver.testBit (t%16) := by
  have q : ∀j : Fin 16,bit j.val (-1)=driver.testBit j.val := by decide +kernel
  rw [clock,show a-1-a=(-1:Int) by omega,same (u:=t%16) (by omega) rfl]
  exact q ⟨_,by omega⟩

end Rule30.Coupler.Flute
