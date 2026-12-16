import Rule30.TideRegisterPort

/-! A seven-cell message at sites 33–39 in phase 11. The
remaining prefix shrinks, admitting both eastern values at every
tick. No condition at or beyond site 40 enters the certificate. -/
namespace Rule30.TideKernel.Watch
open Cursor (drive ticks)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 5000000
variable {x y z r n t u d : Nat}

def front : Nat → Nat × List Nat
  | 0 => (34, [0x2a24e6dc8])
  | 1 => (34, [0x2b7f3a47c])
  | 2 => (34, [0x2901cbe87])
  | 3 => (34, [0x2f82782c8])
  | 4 => (34, [0x20c78c67d])
  | 5 => (34, [0x3168d6b84])
  | 6 => (34, [0x1b2d528cf])
  | 7 => (34, [0x9e55ed70, 0x29e55ed70])
  | 8 => (34, [0x1e3d42519, 0x2e3d42519, 0x3e3d42519])
  | 9 => (34, [0x34567dae, 0x234567dae])
  | 10 => (34, [0x56d384a3, 0x256d384a3, 0x356d384a3])
  | 11 => (33, [0xd25ccfb4, 0x1525ccfb4, 0x1d25ccfb4])
  | 12 => (33, [0x5fc77096, 0x15fc77096])
  | 13 => (33, [0xc06919f2, 0x1406919f2, 0x1c06919f2])
  | 14 => (33, [0x60afae1e, 0x160afae1e])
  | 15 => (33, [0xb1a0a322, 0x131a0a322, 0x1b1a0a322])
  | 16 => (33, [0x9ab1b5f6, 0x19ab1b5f6, 0x1dab1b5f6])
  | 17 => (33, [0x4a9a9412, 0xea9a9412, 0x1ea9a9412])
  | 18 => (32, [0x2aeaf63e, 0xfaeaf63e])
  | 19 => (32, [0xa2a1342, 0x6a2a1342, 0xea2a1342])
  | 20 => (31, [0x1b6b3d66, 0x2b6b3d66])
  | 21 => (31, [0x2929c53b, 0x6929c53b])
  | 22 => (31, [0x2fee6dc8, 0x6fee6dc8])
  | 23 => (31, [0x2023a47c, 0x6023a47c])
  | 24 => (31, [0x3074be87, 0x7074be87])
  | 25 => (31, [0x189782c8, 0x589782c8])
  | 26 => (31, [0x2df0c67d, 0x4df0c67d, 0x6df0c67d])
  | 27 => (31, [0x24196b84, 0x64196b84, 0x74196b84])
  | 28 => (31, [0x162f28cf, 0x3e2f28cf, 0x7e2f28cf])
  | 29 => (30, [0x361ed70, 0x3361ed70])
  | 30 => (30, [0x5322519, 0x1d322519, 0x25322519])
  | 31 => (29, [0x5df7dae, 0xddf7dae, 0x1ddf7dae])
  | 32 => (28, [0x44104a3, 0xc4104a3])
  | 33 => (28, [0x6e38fb4, 0xee38fb4])
  | 34 => (28, [0x234d096, 0xa34d096])
  | 35 => (28, [0x75759f2, 0xb5759f2, 0xf5759f2])
  | 36 => (28, [0x1514e1e, 0x9514e1e])
  | 37 => (28, [0x35b7322, 0xb5b7322, 0xf5b7322])
  | 38 => (27, [0x1491df6, 0x5491df6])
  | 39 => (27, [0x37fa412, 0x57fa412, 0x77fa412])
  | 40 => (27, [0x100be3e, 0x500be3e])
  | 41 => (27, [0x3818342, 0x5818342, 0x7818342])
  | 42 => (27, [0xc2c566, 0x4c2c566])
  | 43 => (27, [0x1666d3b, 0x5666d3b, 0x7666d3b])
  | 44 => (26, [0x13ba5c8, 0x33ba5c8])
  | 45 => (26, [0x1c8bc7c, 0x3c8bc7c])
  | 46 => (26, [0x7d8687, 0x27d8687])
  | 47 => (26, [0x84cac8, 0x284cac8, 0x384cac8])
  | 48 => (25, [0xcf7a7d, 0x1cf7a7d])
  | 49 => (25, [0x710b84, 0x1710b84])
  | 50 => (25, [0x9b98cf, 0x11b98cf, 0x19b98cf])
  | 51 => (25, [0xe8ed70, 0x1a8ed70, 0x1e8ed70])
  | 52 => (25, [0x2d2519, 0xad2519, 0x12d2519])
  | 53 => (24, [0x65fdae, 0xa5fdae, 0xe5fdae])
  | 54 => (24, [0x3c04a3, 0xbc04a3])
  | 55 => (24, [0x460fb4, 0x860fb4, 0xc60fb4])
  | 56 => (24, [0x6b1096, 0xcb1096, 0xeb1096])
  | 57 => (24, [0x29b9f2, 0x79b9f2, 0xa9b9f2])
  | 58 => (23, [0xe8e1e, 0x2e8e1e, 0x6e8e1e])
  | 59 => (22, [0x12d322, 0x22d322])
  | 60 => (22, [0x1e5df6, 0x365df6, 0x3e5df6])
  | 61 => (22, [0x3c412, 0x13c412, 0x23c412])
  | 62 => (21, [0x46e3e, 0x146e3e, 0x1c6e3e])
  | 63 => (20, [0x6a342, 0xea342])
  | 64 => (20, [0x2b566, 0xab566])
  | 65 => (20, [0x6953b, 0xa953b, 0xe953b])
  | 66 => (20, [0x2f5c8, 0xaf5c8])
  | 67 => (20, [0x6147c, 0xa147c, 0xe147c])
  | 68 => (20, [0x33687, 0xb3687])
  | 69 => (20, [0x5d2c8, 0x9d2c8, 0xdd2c8])
  | 70 => (20, [0x45e7d, 0xc5e7d, 0xe5e7d])
  | 71 => (20, [0x3c384, 0x6c384, 0xec384])
  | 72 => (19, [0x264cf, 0x464cf])
  | 73 => (19, [0x3bf70, 0x6bf70, 0x7bf70])
  | 74 => (19, [0x8119, 0x28119, 0x48119])
  | 75 => (18, [0x1c3ae, 0x2c3ae, 0x3c3ae])
  | 76 => (18, [0x64a3, 0x264a3])
  | 77 => (18, [0xbfb4, 0x2bfb4, 0x3bfb4])
  | 78 => (17, [0x8096, 0x18096])
  | 79 => (17, [0xc1f2, 0x1c1f2])
  | 80 => (17, [0x621e, 0x1621e])
  | 81 => (17, [0xb722, 0x13722, 0x1b722])
  | 82 => (17, [0x91f6, 0x191f6, 0x1d1f6])
  | 83 => (17, [0x5a12, 0xfa12, 0x1fa12])
  | 84 => (16, [0xb3e, 0xcb3e])
  | 85 => (16, [0x19c2, 0x79c2, 0x99c2])
  | 86 => (15, [0xe66, 0x2e66, 0x6e66])
  | 87 => (14, [0x13bb, 0x23bb])
  | 88 => (14, [0x1c88, 0x3488, 0x3c88])
  | 89 => (14, [0x7dc, 0x17dc, 0x27dc])
  | 90 => (13, [0x847, 0x1047, 0x1847])
  | 91 => (13, [0xce8, 0x18e8, 0x1ce8])
  | 92 => (13, [0x72d, 0xd2d, 0x172d])
  | 93 => (12, [0x1e4, 0x5e4, 0x9e4])
  | 94 => (11, [0x23f, 0x43f, 0x63f])
  | 95 => (11, [0x340, 0x640, 0x740])
  | 96 => (11, [0x161, 0x3e1, 0x561])
  | 97 => (10, [0x32, 0x132, 0x332])
  | 98 => (9, [0x5f, 0x1df])
  | 99 => (9, [0x40, 0xc0, 0x1c0])
  | 100 => (8, [0x60, 0xe0])
  | 101 => (8, [0x31, 0xb1])
  | _ => (0, [])

def width (j : Nat) := (front j).1

def known (j z : Nat) := z%2^(width j)∈(front j).2

def goal (j : Nat) := if j=101 then true else tone (11+j)

private instance (j z : Nat) : Decidable (known j z) := by unfold known;infer_instance

private def checkOne (j : Nat) :=
  width (j+1)≤width j ∧ (front j).2.all (fun z =>
    decide (known (j+1) (tick (11+j) z) ∧
      known (j+1) (tick (11+j) (z+2^(width j)))))=true

private theorem valid : ∀j : Fin 101,checkOne j.val := by
  unfold checkOne
  decide +kernel

private theorem visible : ∀j : Fin 102,0<width j.val ∧
    (front j.val).2.all (fun z => z.testBit 0 == goal j.val)=true := by decide +kernel

theorem noWider (l : n≤101) : width n≤34 := by
  have h : ∀j : Fin 102,width j.val≤34 := by decide +kernel
  exact h ⟨n,by omega⟩

theorem receipt (l : n≤101) (g : known n x) : x.testBit 0=goal n := by
  have h : 0<width n ∧ (front n).2.all (fun z => z.testBit 0 == goal n)=true :=
    visible ⟨n,by omega⟩
  have a := List.all_eq_true.mp h.2 _ g
  rw [Nat.testBit_mod_two_pow,decide_eq_true h.1,Bool.true_and] at a
  exact beq_iff_eq.mp a

theorem sameFront (e : x%2^34=y%2^34) (l : n≤101) (g : known n x) : known n y := by
  unfold known
  rw [←lowerEq e (noWider l)]
  exact g

theorem nextFront (l : n<101) (g : known n x) (e : t%22=11) :
    known (n+1) (tick (t+n) x) := by
  have h : checkOne n := valid ⟨n,l⟩
  have b : known (n+1) (tick (11+n) (x%2^(width n))) ∧
      known (n+1) (tick (11+n) (x%2^(width n)+2^(width n))) :=
    of_decide_eq_true (List.all_eq_true.mp h.2 _ g)
  rw [show tick (t+n) x=tick (11+n) x by unfold tick drive;rw [show (t+n)%11=(11+n)%11 by omega]]
  have q (z : Nat) (w : x%2^(width n+1)=z) (a : known (n+1) (tick (11+n) z)) :
      known (n+1) (tick (11+n) x) := by
    have v := trim (show x%2^(width n+1)=z%2^(width n+1) by rw [←w,Nat.mod_mod]) (11+n)
    unfold known
    rw [lowerEq v h.1]
    exact a
  rcases oneMore (x:=x) (n:=width n) rfl with f|f
  · exact q _ f b.1
  exact q _ f b.2

theorem beginFront (e : x%2^34=0x2a24e6dc8) : known 0 x := by
  change x%2^34∈[0x2a24e6dc8]
  rw [e]
  decide

end Rule30.TideKernel.Watch
