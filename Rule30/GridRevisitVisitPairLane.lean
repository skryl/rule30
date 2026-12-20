import Rule30.GridRevisitVisitThreeController

/-!
Four packed pages for the 40-ray field. The first 37 bits of each lane repeat between pages. The remaining pages are stored as compact three-bit differences, expanded before verification.
-/
namespace Rule30.Grid.Revisit.Visit
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Saturate
open TwentyThree.ArrayBit.Parallel.Ripple (history)
open Arithmetic (Unitriangular Transform)
set_option maxHeartbeats 13000000
set_option maxRecDepth 8000
set_option Elab.async false

namespace PairRegister

set_option exponentiation.threshold 24576

def units : Nat := (2^21504-1)/(2^42-1)
def spread (v : Nat) := (v <<< 2) * units
def mask := spread (2^40-1)
def block (w : Nat) (i : Fin 512) := (w >>> (42*i.val))%2^42
def sample40 (w : Nat) (i : Fin 512) := block w i >>> 2

def drive (c : Carry) (w : Nat) :=
  (w ^^^ ((w <<< 1) ||| (w <<< 2) ||| spread (Repeat.border c))) &&& mask
def driveMany : Trace → Nat → Nat
  | [],w => w
  | c::u,w => drive c (driveMany u w)

def pad (x : Tape) : Tape
  | 0 | 1 => false
  | i+2 => x i

def Lane (w : Nat) (i : Fin 512) (x : Tape) :=
  ∀j<42,w.testBit (42*i.val+j)=pad x j

variable {w j v : Nat} {i : Fin 512} {x : Tape}

private theorem checked : ∀i : Fin 512,
    block mask i=((2^40-1) <<< 2) ∧
    ∀c : Carry,block (spread (Repeat.border c)) i=(Repeat.border c <<< 2) := by
  have u : ∀i : Fin 512, block mask i=((2^40-1) <<< 2) := by decide +kernel
  intro i
  refine ⟨u i,?_⟩
  intro c
  cases c <;> revert i <;> decide +kernel

theorem fromBlock (e : block w i=v <<< 2) (l : j<42) :
    w.testBit (42*i.val+j)=(decide (j≥2) && v.testBit (j-2)) := by
  have f := congrArg (fun t : Nat => t.testBit j) e
  simpa only [block,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,Nat.testBit_shiftLeft,
    decide_eq_true l,Bool.true_and] using f

theorem Lane.next (h : Lane w i x) (c : Carry) :
    Lane (drive c w) i (fill c x) := by
  intro j l
  rw [drive,Nat.testBit_and,fromBlock (checked i).1 l]
  match j with
  | 0 | 1 => simp [pad]
  | j+2 =>
    have m : j<40 := by omega
    rw [Nat.testBit_two_pow_sub_one,Nat.add_sub_cancel,
      decide_eq_true (by omega : j+2≥2),decide_eq_true m]
    simp only [Bool.true_and,Bool.and_true,Nat.testBit_xor,Nat.testBit_or,
      Nat.testBit_shiftLeft,decide_eq_true (by omega : 42*i.val+(j+2)≥1),
      decide_eq_true (by omega : 42*i.val+(j+2)≥2)]
    rw [show 42*i.val+(j+2)-1=42*i.val+(j+1) by omega,
      show 42*i.val+(j+2)-2=42*i.val+j by omega,h _ l,h _ (by omega),h _ (by omega),
      fromBlock ((checked i).2 c) l,Nat.add_sub_cancel,decide_eq_true (by omega : j+2≥2)]
    simp only [Bool.true_and,pad]
    match j with
    | 0 => cases c <;> cases a : x 0 <;> simp only [pad,fill,a] <;> rfl
    | 1 => cases c <;> cases a : x 0 <;> simp only [pad,fill,a] <;> rfl
    | j+2 =>
      have a : Repeat.border c<2^(j+2) := Nat.lt_of_lt_of_le
        (show Repeat.border c<2^2 by cases c <;> decide)
        (Nat.pow_le_pow_right (by decide) (by omega))
      simp [Nat.testBit_lt_two_pow a,pad,fill,push]

theorem Lane.all (h : Lane w i x) (t : Trace) :
    Lane (driveMany t w) i (fillTrace t x) := by
  induction t with
  | nil => exact h
  | cons c t ih => exact ih.next c

def basePage : Nat := 0x1334d5002e03a86d000b81122e9002e0c94c8000b8c7b5b5002e15dc75000b872a0c9002e0b9cc0000b8145fd5002e3309ad000b823c7e9002e347988000b8480eb5002e180a35000b8f845c9002e263b80000b88fe6d5002e2142ed000b835a0e9002e2da048000b86bd7b5002e3b2cf5000b81b32c9002e0edf40000b88aadd5002e39732d000b8486de9002e2b2508000b887fcb5002e016eb5000b8f067c9002e0c2c00000b807a4d5002e39346d000b81d32e9002e34f8c8000b80c85b5002e24f875000b8ad30c9002e3368c0000b8df6fd5002e3e95ad000b88877e9002e3f8588000b89e1eb5002e072635000b8cbf5c9002e369780000b8a4f6d5002e178eed000b89e30e9002e16a448000b87247b5002e2fe8f5000b8bdc2c9002e1e4340000b8097dd5002e19472d000b8657de9002e0a5108000b8aaacb5002e2e42b5000b81e57c9002e20f000000b88af4d5002e15986d000b85ae2e9002e0344c8000b84af5b5002e0bec75000b86be0c9002e05ccc0000b8159fd5002e3b39ad000b88207e9002e3c4988000b8c1ceb5002e2e1a35000b8ac85c9002e3f0b80000b8c326d5002e2932ed000b84f60e9002e341048000b83597b5002e07bcf5000b849f2c9002e2c8f40000b8e46dd5002e19c32d000b8f5ade9002e16d508000b8c43cb5002e005eb5000b8ab27c9002e2e1c00000b87964d5002e39a46d000b85cf2e9002e3ec8c8000b86cc5b5002e358875000b8b0f0c9002e1118c0000b895afd5002e2245ad000b866b7e9002e1fd588000b829deb5002e2af635000b8acb5c9002e164780000b80b36d5002e139eed000b89e70e9002e083448000b83207b5002e2bf8f5000b82782c9002e04d340000b8d5bdd5002e22772d000b85c3de9002e320108000b8aa6cb5002e1bf2b5000b82b97c9002e0d8000000b88d34d5002e2a286d000b81f22e9002e0814c8000b889b5b5002e2e5c75000b8c0a0c9002e1e1cc0000b8825fd5002e2789ad000b8f9c7e9002e2af988000b8c60eb5002e158a35000b8d645c9002e3bbb80000b87de6d5002e1ec2ed000b89ba0e9002e032048000b8d5d7b5002e32acf5000b85d32c9002e1c5f40000b8c8add5002e18f32d000b81a6de9002e2da508000b825fcb5002e34eeb5000b8b667c9002e3cac00000b899a4d5002e2bb46d000b84b32e9002e2078c8000b83285b5002e017875000b85b30c9002e11e8c0000b8896fd5002e3315ad000b8f677e9002e310588000b88c1eb5002e19a635000b849f5c9002e141780000b8e6f6d5002e120eed000b84830e9002e1c2448000b8d047b5002e1668f5000b817c2c9002e22c340000b8837dd5002e39c72d000b85f7de9002e08d108000b8c8acb5002e28c2b5000b84057c9002e067000000b804f4d5002e1b186d000b814e2e9002e37c4c8000b83cf5b5002e086c75000b879e0c9002e244cc0000b86b9fd5002e07b9ad000b86407e9002e39c988000b8d3ceb5002e2e9a35000b85285c9002e128b80000b8ed26d5002e18b2ed000b86560e9002e109048000b82397b5002e153cf5000b817f2c9002e1c0f40000b87a6dd5002e0b432d000b82bade9002e165508000b83a3cb5002e1fdeb5000b89927c9002e1c9c00000b8c764d5002e39246d000b856f2e9002e0348c8000b86ac5b5002e2c0875000b852f0c9002e1a98c0000b8fbafd5002e0ac5ad000b8f4b7e9002e1a5588000b833deb5002e227635000b8eab5c9002e2fc780000b83d36d5002e0d1eed000b80070e9002e23b448000b86807b5002e2a78f5000b88582c9002e3e5340000b89bbdd5002e36f72d000b8863de9002e268108000b8e86cb5002e2072b5000b84d97c9002e3e0000000b83b34d5002e25a86d000b86922e9002e1694c8000b8ffb5b5002e3fdc75000b8faa0c9002e219cc0000b8bc5fd5002e1509ad000b81bc7e9002e1a7988000b8100eb5002e0a0a35000b84045c9002e103b80000b8e7e6d5002e0342ed000b87da0e9002e03a048000b883d7b5002e2d2cf5000b82332c9002e00df40000b8d2add5002e1f732d000b8506de9002e0d2508000b80ffcb5002e0b6eb5000b87867c9002e0e2c00000b86fa4d5002e07346d000b81532e9002e3af8c8000b89485b5002e2af875000b81530c9002e1168c0000b8676fd5002e1895ad000b8a077e9002e058588000b8661eb5002e152635000b863f5c9002e209780000b87cf6d5002e298eed000b83630e9002e28a448000b85a47b5002e05e8f5000b825c2c9002e384340000b8617dd5002e3f472d000b8cd7de9002e0c5108000b802acb5002e3842b5000b8f657c9002e32f000000b892f4d5002e0f986d000b892e2e9002e3144c8000b8d2f5b5002e39ec75000b8b3e0c9002e13ccc0000b82d9fd5002e1d39ad000b85a07e9002e164988000b879ceb5002e201a35000b8f485c9002e290b80000b8eb26d5002e0732ed000b82760e9002e221048000b8cd97b5002e25bcf5000b811f2c9002e368f40000b80c6dd5002e3fc32d000b81dade9002e30d508000b8bc3cb5002e1a5eb5000b82327c9002e341c00000b85164d5002e37a46d000b8f4f2e9002e34c8c8000b844c5b5002e0b8875000b838f0c9002e3318c0000b86dafd5002e0045ad000b8eeb7e9002e29d588000b8c1deb5002e28f635000b874b5c9002e244780000b83336d5002e1d9eed000b8b670e9002e3a3448000b86a07b5002e01f8f5000b81f82c9002e22d340000b82dbdd5002e3c772d000b8543de9002e100108000b8226cb5002e1df2b5000b8d397c9002e1f8000000b84534d5002e20286d000b81722e9002e3214c8000b821b5b5002e305c75000b8a8a0c9002e181cc0000b83a5fd5002e1989ad000b851c7e9002e20f988000b8de0eb5002e378a35000b8be45c9002e39bb80000b845e6d5002e0cc2ed000b8c3a0e9002e192048000b82dd7b5002e18acf5000b81532c9002e2e5f40000b8d0add5002e3af32d000b8a26de9002e2fa508000b88dfcb5002e2eeeb5000b8ae67c9002e2aac00000b881a4d5002e21b46d000b8b332e9002e0278c8000b80a85b5002e3f7875000b87330c9002e2be8c0000b8d16fd5002e1115ad000b8de77e9002e0f0588000b8141eb5002e3ba635000b881f5c9002e1a1780000b88ef6d5002e040eed000b8c030e9002e022448000b82847b5002e0868f5000b8afc2c9002e2cc340000b84b7dd5002e03c72d000b8a77de9002e2ed108000b8d0acb5002e22c2b5000b82857c9002e107000000b88cf4d5002e35186d000b8cce2e9002e19c4c8000b894f5b5002e1e6c75000b811e0c9002e0e4cc0000b8939fd5002e31b9ad000b83c07e9002e27c988000b80bceb5002e309a35000b88a85c9002e288b80000b8d526d5002e36b2ed000b8bd60e9002e3e9048000b83b97b5002e133cf5000b82ff2c9002e160f40000b8026dd5002e19432d000b853ade9002e105508000b8823cb5002e11deb5000b8d127c9002e269c00000b8bf64d5002e23246d000b83ef2e9002e2948c8000b882c5b5002e020875000b87af0c9002e2898c0000b8f3afd5002e34c5ad000b89cb7e9002e285588000b85bdeb5002e007635000b852b5c9002e11c780000b88536d5002e071eed000b8d870e9002e31b448000b81007b5002e2078f5000b82d82c9002e145340000b803bdd5002e04f72d000b85e3de9002e108108000b8d06cb5002e2672b5000b81597c9002e000000000b8

def delta (p : Nat) := match p%4 with
  | 0 => 0
  | 1 => 0x76f27b3ffafdf6b7f976d24df6ff7fa7fecdafbe7ffff6f9acdf7ff7b66da593f97ed3ffad9a5feeb2ebaf9f4f2ff2cdbd9b497d9ee97db37ff5feefbeb6db26b74b35ffdd3793492f9e7be6d2eff7f65d34fa69feb6f9acf2dd65b259adb7edbf92cb64dbc9e5b66be7d66bb796ebedbf4f65f35f27d3cd2fd36fecdb6975f75f65ffeb77f3cdacd24d66d24d7dde5bf4927f6ebef977b26fe6f76b6cdaed64b779febe4d74fffb6c936b27b7ebb59779b5f6dbae9eed76d659f7f74d66ba4b
  | 2 => 0xc965b2cb65965b6592d96db6c96596d92d96596d92cb6cb2592d925b2cb2db2cb24925b6496d964b24b6d96d92592596c96db64b2d925b64b24b6c92d92c965b6db2cb25b64b2d92db2c96c92496cb6cb2c96c924924b6db6db2592db6db2cb2c924b2cb2cb6496d92db2db6cb6db2d96cb65b2cb6c92db2c96c96d96496592db6d92d964b25b2596db2c96cb2db64924b6d924b65b24b25b2db2c92cb6db2c96db2db24924b2496c925b25924b2d964b6d92d96592592592c92cb2cb2cb2cb2
  | _ => 0x2ddeed66d64f3f9b4f3df6dfadd3cdec9a7f649ac9a6d36f67bbc93ed3fbecf66fa5bf6d76beed37df79e4bbf9e49e7fe6bfdba4fa5fb49ee92cdb59f5d369ef93dd6c934feef7ff66fbc9bdbf5daed3cb6fdfdf25db6be5d64baed6cbe4d27be4ff5d3dbe5b3e92ddaeb2f9eeb27da69addac96cd7cb75b74f6dda7f6dbbe93cd2e9b59ae9f5b67f6db3df7db34f3ed2db6c9b7926faedef9af92dd35fe7b3f93efb7d3fbad924937fffdecda7dfebaebfe926965f25bbdb3efae92db3fdfdd

def separate (n v : Nat) :=
  let m := (2^21504-1)/(2^(42*n)-1)*(2^(3*n)-1)
  (v ||| (v <<< (39*n))) &&& m

def page (p : Nat) :=
  basePage ^^^ (([256,128,64,32,16,8,4,2,1].foldl (fun v n => separate n v) (delta p)) <<< 39)

end PairRegister

end Rule30.Grid.Revisit.Visit
