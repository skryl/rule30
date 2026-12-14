import Rule30.TappedContacts
import Rule30.TappedPrefix

/-!
One concrete repeated program. Verify a larger lattice of phases on
the band from −40 through 19, followed by the fixed right background.
-/
namespace Rule30.Ruler.Tapped.Flow.Demo
open Six.Route.Wide

def grid : Nat → Nat
  | 0 => 0xf8710fc710fc710
  | 1 => 0xf8710fc735b1c51
  | 2 => 0xf8710fc717a7991
  | 3 => 0xf8710fc731cf92e
  | 4 => 0xf8710fc7136c96f
  | 5 => 0xf8710fc7375951c
  | 6 => 0xf8710fc714f0d8d
  | 7 => 0xf8710fc73315fcd
  | 8 => 0xf8710fc710b76d0
  | 9 => 0xf8710fc735c0f2a
  | 10 => 0xf8710fc717f536e
  | 11 => 0xf8710fc73189eaf
  | 12 => 0xf8710fc7131a2b9
  | 13 => 0xf8710fc73703f08
  | 14 => 0xf8710fc714b7570
  | 15 => 0xf8710fc73340e66
  | 16 => 0xf8710fc710ced91
  | 17 => 0xf8710fc73594421
  | 18 => 0xf8710fc71786323
  | 19 => 0xf8710fc731e1a30
  | 20 => 0xf8710fc7134b385
  | 21 => 0xf8710fc7377e5ec
  | 22 => 0xf8710fc714d37a4
  | 23 => 0xf8710fc7333aa0a
  | 24 => 0xf8710fc7109af26
  | 25 => 0xf8710fc735f1aba
  | 26 => 0xf8710fc717c431b
  | 27 => 0xf8710fc731bb4f5
  | 28 => 0xf8710fc7132bf38
  | 29 => 0xf8710fc7373220e
  | 30 => 0xf8710fc71488c9e
  | 31 => 0xf8710fc7337a51a
  | 32 => 0xf8710fc710ffca4
  | 33 => 0xf8710fc735b34d0
  | 34 => 0xf8710fc717a4d0f
  | 35 => 0xf8710fc731cc360
  | 36 => 0xf8710fc7136e570
  | 37 => 0xf8710fc7375b05b
  | 38 => 0xf8710fc714f377a
  | 39 => 0xf8710fc7331791e
  | 40 => 0xf8710fc710b5f0b
  | 41 => 0xf8710fc735c31cc
  | 42 => 0xf8710fc717f6677
  | 43 => 0xf8710fc7318b41b
  | 44 => 0xf8710fc71318f6c
  | 45 => 0xf8710fc737011c2
  | 46 => 0xf8710fc714b4772
  | 47 => 0xf8710fc73342202
  | 48 => 0xf8710fc710cdbac
  | 49 => 0xf8710fc73596012
  | 50 => 0xf8710fc71785961
  | 51 => 0xf8710fc731e3479
  | 52 => 0xf8710fc71349c55
  | 53 => 0xf8710fc7377c1e1
  | 54 => 0xf8710fc714d1747
  | 55 => 0xf8710fc73338712
  | 56 => 0xf8710fc7109998b
  | 57 => 0xf8710fc735f3fa2
  | 58 => 0xf8710fc717c7ee4
  | 59 => 0xf8710fc731b8a57
  | 60 => 0xf8710fc71329168
  | 61 => 0xf8710fc737308dc
  | 62 => 0xf8710fc7148a156
  | 63 => 0xf8710fc73378f8e
  | 64 => 0xf8710fc710fd769
  | _ => 0

def shift : Nat → Nat
  | 0 => 0xf87102f95d20e8c
  | 1 => 0xf87102f97109fc2
  | 2 => 0xf87102f95838139
  | 3 => 0xf87102f975b0442
  | 4 => 0xf87102f95e55e80
  | 5 => 0xf87102f9738c326
  | 6 => 0xf87102f95ba8194
  | 7 => 0xf87102f977b7836
  | 8 => 0xf87102f95d5f592
  | 9 => 0xf87102f97149819
  | 10 => 0xf87102f9587d669
  | 11 => 0xf87102f975c9fc7
  | 12 => 0xf87102f95e187b0
  | 13 => 0xf87102f973d1f9b
  | 14 => 0xf87102f95bea3f2
  | 15 => 0xf87102f977d4371
  | 16 => 0xf87102f95d16cac
  | 17 => 0xf87102f9713fadf
  | 18 => 0xf87102f9581a66b
  | 19 => 0xf87102f9758c6e8
  | 20 => 0xf87102f95e7e8c6
  | 21 => 0xf87102f973b781e
  | 22 => 0xf87102f95b8afb9
  | 23 => 0xf87102f9778d22b
  | 24 => 0xf87102f95d7bad5
  | 25 => 0xf87102f9716e63a
  | 26 => 0xf87102f9584cc80
  | 27 => 0xf87102f975ee99d
  | 28 => 0xf87102f95e27cd0
  | 29 => 0xf87102f973fbdb6
  | 30 => 0xf87102f95bd7ab2
  | 31 => 0xf87102f977fabda
  | 32 => 0xf87102f95d23e37
  | 33 => 0xf87102f9710b4f4
  | 34 => 0xf87102f9583bd4d
  | 35 => 0xf87102f975b25bf
  | 36 => 0xf87102f95e5614e
  | 37 => 0xf87102f9738e24f
  | 38 => 0xf87102f95bab21b
  | 39 => 0xf87102f977b4fa1
  | 40 => 0xf87102f95d5cf2c
  | 41 => 0xf87102f9714b873
  | 42 => 0xf87102f9587efcb
  | 43 => 0xf87102f975cbc76
  | 44 => 0xf87102f95e1b180
  | 45 => 0xf87102f973d3c34
  | 46 => 0xf87102f95be95c5
  | 47 => 0xf87102f977d7f3e
  | 48 => 0xf87102f95d144b4
  | 49 => 0xf87102f9713c0fe
  | 50 => 0xf87102f9581925f
  | 51 => 0xf87102f9758ef64
  | 52 => 0xf87102f95e7dfb0
  | 53 => 0xf87102f973b42ff
  | 54 => 0xf87102f95b887e4
  | 55 => 0xf87102f9778f6f8
  | 56 => 0xf87102f95d7861c
  | 57 => 0xf87102f9716c557
  | 58 => 0xf87102f9584fa73
  | 59 => 0xf87102f975ec90e
  | 60 => 0xf87102f95e25f42
  | 61 => 0xf87102f973f9ac7
  | 62 => 0xf87102f95bd4109
  | 63 => 0xf87102f977f848e
  | 64 => 0xf87102f95d21581
  | _ => 0

def batch1 := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000aaaaaaaaaaaaaaaa5555555555555555ffffffffffffffff99999999999999992d2d2d2d2d2d2d2d0000000000000000b6b6b6b6b6b6b6b6b748b748b748b74891a26e5d91a26e5d5f9a82b85f9a82b8b5ca239fb5ca239fafe6a8c8afe6a8c82c126af0d3ed950fcce0b1e155edd70d4ae7d177496b756aed9924aada1ddd7dfb50a554eec99be7eccdf4ccde5b2a81a91b6955cc2c1ccc5cf8b70113c3e15f0528b25cc44033278816f1e7ad5ba1014876e3b21dce5548a367eec06b8188bba1327553b73197012eef88a5084cf047
def batch2 := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa5555555555555555666666666666666678787878787878784444444444444444a2a2a2a2a2a2a2a2728d728d728d728d81867e7981867e799f55c4f19f55c4f186e4046686e40466e69f8d16e69f8d167090a3368f6f5cc9b1196994c00c662276c9f33c9825fd01e160227adf53d48212299ed64bb99bcf816851241cac367d21ca90599b542045b3ee30668a2e06d2a6da0947bf3e2453435ad27eef621dcda687888b1b1e6dbdcc3cd932c38de1dedddcb1e16bd8ad5bb7c85cdc15dbf866
def batch3 := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffff00000000000000000000000000000000ffffffffffffffffaaaaaaaaaaaaaaaa000000000000000055555555555555559999999999999999f0f0f0f0f0f0f0f09999999999999999b6b6b6b6b6b6b6b6ab54ab54ab54ab54ab72548dab72548d50f6c79e50f6c79e448bed55448bed5593d4e16c93d4e16c7a2a731385d58cecb172a80b6d22e7855db9729d43fbeaeb314213d25bc92f98bde25af379a23c480217bfb26f2264f9a739087b053f5f0c3f111252ad3de76ff570b5afd74d8aa8f1119331994538ccd27278a238f259404c18757821c1dd396ee341f2f98f34a6473aac18e98aa4c4

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem verified0 :
    scan64 (strips grid) 1024=batch1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem verified1 :
    scan64 batch1 1024=batch2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem verified2 :
    scan64 batch2 1024=batch3 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem verified3 :
    scan64 batch3 1024=strips (fun j => grid (j+1)) := by decide +kernel

private theorem sum (r n k : Nat) :
    scan64 r (n+k)=scan64 (scan64 r n) k := by
  induction n generalizing r with
  | zero => simp [scan64]
  | succ n ih =>
    rw [Nat.succ_add,scan64,scan64]
    split <;> rw [ih]

theorem verified :
    scan64 (strips grid) 4096=strips (fun j => grid (j+1)) := by
  rw [show 4096=1024+(1024+(1024+1024)) by decide,sum,verified0,sum,verified1,sum,verified2,verified3]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem shifted : scan64 batch2 224=strips shift := by decide +kernel

theorem standard {x : Row} {i n : Nat} {f g : Nat → Nat} (lt : i<64)
    (a : Band x (f i)) (e : scan64 (strips f) n=strips g) :
    Band (frame x (12*n)) (g i) := by
  have b := accept.many lt ((at_lane lt f).mpr a) n
  rw [e,at_lane lt] at b
  exact b

theorem offset_shift : scan64 (strips grid) (1024+(1024+224))=strips shift := by
  rw [sum,verified0,sum,verified1,shifted]

end Rule30.Ruler.Tapped.Flow.Demo
