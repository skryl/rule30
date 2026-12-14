import Rule30.SensorWitness

/-!
A verified finite compiler for the first eight rescan rounds.
Thirteen initial bits realize every eight-bit sequence.
-/
namespace Rule30.Sensor.Rescan

def data (u : Nat) : Nat :=
  (0x13810808a04608581d83de0fc0040e580461ca09484e84f607a03a83f81fa2360eb82380e043a03c882849e20212003883ce38407001f010a012026845878041e08292b83860820e410309a600e027807823a95604c87c896280609287981fe10a04f8e88efa4be03d840811a02600e822840a07e04484f023e74e0408ed026220c01c03983b204e202a0e871204c0ef8f990a61de09f93481164140e589680420f60728fd820639c024926937ee4607b915012287401c89181e246e3c29f590e025601d89e892a1fc1269c580001c2088879026008408680083ea0740f282780221fe00783d020209204e8e3007e00408b848810e13e0e8097882a03a07991b0f4223c03c081808002400f91c843040a00484d021013200800f87863f402390d81ea1d4094099072284a11c09f83a20ec86008f80ee3b20f984b004a3821c080880400ee00387a81200442541d107ba0960098f580e24b24f83c680e61364ce80704229fe0959fd076a1120218ed83da3ba23789d87de1261399f38ff00fa4a6a0f896a3c4049843008285a0e011a913e79642001c881a72c3f69010e0a7fa >>> (13*u)) % 8192

def packed (u : Nat) := (data u <<< 4) ||| 5

def bundle (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => bundle f n ||| (f n <<< (3072*n))

def low := ((1:Nat) <<< 2618)-1

def introBits (z : Nat) := bundle (fun _ => prefixBits false) 16 |||
  ((z &&& bundle (fun _ => low) 16) <<< 373)

def pass (z : Nat) := play (introBits z) 373

def batch (a : Nat) : Nat → Nat
  | 0 => bundle (fun i => packed (16*a+i)) 16
  | n+1 => pass (batch a n)

def cert (a i n : Nat) :=
  test ((batch a n >>> (3072*i)) % 128) == (16*a+i).testBit n

abbrev Verified (a : Nat) := ∀ n : Fin 8, ∀ i : Fin 16, cert a i.val n.val=true

end Rule30.Sensor.Rescan
