import Rule30.TideRegisterPacket

/-! Response to an arbitrary succession of phase-11 transmissions.
After the first request only the next copy can affect the verified
prefix. It can be absent, idle, or another request. -/
namespace Rule30.TideKernel.Watch.RepeatPort
open Cursor (drive ticks)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 5000000
variable {x y z r n t u d : Nat}

def symbol (b : Bool) := if b then 212 else 213

def replace (z : Nat) (b : Bool) := z%2^27+2^27*symbol b

private def group0 : Nat → Nat × List Nat
  | 0 => (35, [0x6a24e6dc8])
  | 1 => (35, [0x2b7f3a47c])
  | 2 => (35, [0x2901cbe87, 0x6901cbe87])
  | 3 => (35, [0x2f82782c8, 0x6f82782c8])
  | 4 => (35, [0x20c78c67d, 0x60c78c67d])
  | 5 => (35, [0x3168d6b84, 0x7168d6b84])
  | 6 => (35, [0x1b2d528cf, 0x5b2d528cf])
  | 7 => (35, [0x29e55ed70, 0x49e55ed70, 0x69e55ed70])
  | 8 => (35, [0x2e3d42519, 0x6e3d42519, 0x7e3d42519])
  | 9 => (35, [0x34567dae, 0x234567dae, 0x634567dae])
  | 10 => (34, [0x56d384a3, 0x356d384a3])
  | _ => (0, [])

private def group1 : Nat → Nat × List Nat
  | 0 => (34, [0xd25ccfb4, 0x1525ccfb4, 0x2d25ccfb4])
  | 1 => (34, [0x15fc77096, 0x25fc77096, 0x35fc77096])
  | 2 => (34, [0x1406919f2, 0x3406919f2, 0x3c06919f2])
  | 3 => (34, [0x60afae1e, 0x160afae1e, 0x360afae1e])
  | 4 => (34, [0xb1a0a322, 0x131a0a322, 0x2b1a0a322, 0x331a0a322])
  | 5 => (34, [0x19ab1b5f6, 0x1dab1b5f6, 0x29ab1b5f6, 0x39ab1b5f6, 0x3dab1b5f6])
  | 6 => (34, [0x4a9a9412, 0xea9a9412, 0x24a9a9412, 0x2ea9a9412])
  | 7 => (34, [0xfaeaf63e, 0x12aeaf63e, 0x22aeaf63e, 0x2faeaf63e, 0x32aeaf63e, 0x3faeaf63e])
  | 8 => (33, [0xa2a1342, 0x10a2a1342, 0x16a2a1342, 0x1ea2a1342])
  | 9 => (32, [0x1b6b3d66, 0x2b6b3d66, 0x9b6b3d66])
  | 10 => (32, [0x2929c53b, 0x6929c53b, 0xa929c53b, 0xe929c53b])
  | _ => (0, [])

private def group2 : Nat → Nat × List Nat
  | 0 => (32, [0x2fee6dc8, 0x6fee6dc8, 0xa7ee6dc8, 0xafee6dc8, 0xefee6dc8])
  | 1 => (32, [0x2023a47c, 0x6023a47c, 0xa023a47c, 0xb823a47c, 0xe023a47c])
  | 2 => (32, [0x3074be87, 0x7074be87, 0x8c74be87, 0xb074be87, 0xf074be87])
  | 3 => (31, [0x189782c8, 0x569782c8, 0x589782c8])
  | 4 => (31, [0x2df0c67d, 0x4df0c67d, 0x52f0c67d, 0x6df0c67d])
  | 5 => (31, [0x24196b84, 0x5e196b84, 0x64196b84, 0x74196b84])
  | 6 => (31, [0x162f28cf, 0x3e2f28cf, 0x432f28cf, 0x7e2f28cf])
  | 7 => (30, [0x361ed70, 0x25e1ed70, 0x3361ed70])
  | 8 => (30, [0x5322519, 0x1d322519, 0x25322519, 0x3c322519])
  | 9 => (30, [0x5df7dae, 0x65f7dae, 0xddf7dae, 0x25df7dae, 0x2ddf7dae, 0x3ddf7dae])
  | 10 => (29, [0x44104a3, 0xbc104a3, 0xc4104a3, 0x144104a3, 0x1c4104a3])
  | _ => (0, [])

private def group3 : Nat → Nat × List Nat
  | 0 => (29, [0x6e38fb4, 0x8638fb4, 0xee38fb4, 0x16e38fb4, 0x18638fb4, 0x1ee38fb4])
  | 1 => (29, [0x234d096, 0xa34d096, 0xcb4d096, 0x1234d096, 0x1a34d096, 0x1cb4d096])
  | 2 => (29, [0x75759f2, 0x79759f2, 0xb5759f2, 0x175759f2, 0x179759f2, 0x1b5759f2, 0x1f5759f2])
  | 3 => (29, [0x1514e1e, 0x8f14e1e, 0x9514e1e, 0x10f14e1e, 0x11514e1e, 0x18f14e1e, 0x19514e1e])
  | 4 => (28, [0x35b7322, 0x91b7322, 0xb5b7322, 0xd1b7322, 0xf5b7322])
  | 5 => (28, [0x1491df6, 0x5491df6, 0x5a91df6, 0x9491df6, 0xd491df6, 0xfa91df6])
  | 6 => (28, [0xafa412, 0x37fa412, 0x4afa412, 0x57fa412, 0xb7fa412, 0xcafa412, 0xd7fa412, 0xf7fa412])
  | 7 => (27, [0x100be3e, 0x1a0be3e, 0x500be3e, 0x7a0be3e])
  | 8 => (27, [0xb18342, 0x2b18342, 0x3818342, 0x5818342, 0x6b18342, 0x7818342])
  | 9 => (27, [0xc2c566, 0x19ac566, 0x29ac566, 0x4c2c566, 0x59ac566, 0x69ac566])
  | 10 => (27, [0x1666d3b, 0x2ea6d3b, 0x4ea6d3b, 0x5666d3b, 0x6ea6d3b, 0x7666d3b])
  | _ => (0, [])

private def group4 : Nat → Nat × List Nat
  | 0 => (27, [0x13ba5c8, 0x22ba5c8, 0x33ba5c8, 0x53ba5c8, 0x62ba5c8, 0x72ba5c8, 0x73ba5c8])
  | 1 => (27, [0x1c8bc7c, 0x1e8bc7c, 0x368bc7c, 0x3c8bc7c, 0x5c8bc7c, 0x768bc7c, 0x7c8bc7c])
  | 2 => (26, [0x7d8687, 0x12d8687, 0x22d8687, 0x27d8687])
  | 3 => (25, [0x84cac8, 0x164cac8, 0x184cac8, 0x1e4cac8])
  | 4 => (25, [0x3f7a7d, 0xcf7a7d, 0x13f7a7d, 0x1cf7a7d])
  | 5 => (25, [0x410b84, 0x710b84, 0x1410b84, 0x1710b84, 0x1c10b84])
  | 6 => (25, [0x6398cf, 0x9b98cf, 0xe398cf, 0x11b98cf, 0x16398cf, 0x19b98cf, 0x1e398cf])
  | 7 => (24, [0x34ed70, 0xa8ed70, 0xb4ed70, 0xe8ed70])
  | 8 => (24, [0x2d2519, 0x572519, 0x972519, 0xad2519, 0xd72519])
  | 9 => (24, [0x51fdae, 0x65fdae, 0xa5fdae, 0xd1fdae, 0xe5fdae, 0xf1fdae])
  | 10 => (24, [0x1a04a3, 0x3c04a3, 0x5a04a3, 0xbc04a3, 0xda04a3])
  | _ => (0, [])

private def group5 : Nat → Nat × List Nat
  | 0 => (24, [0x2b0fb4, 0x460fb4, 0x4b0fb4, 0x860fb4, 0xab0fb4, 0xc60fb4, 0xcb0fb4])
  | 1 => (24, [0x699096, 0x6b1096, 0x799096, 0xa99096, 0xcb1096, 0xe99096, 0xeb1096, 0xf99096])
  | 2 => (23, [0xef9f2, 0x29b9f2, 0x2ef9f2, 0x79b9f2])
  | 3 => (23, [0xe8e1e, 0x120e1e, 0x220e1e, 0x2e8e1e, 0x520e1e, 0x620e1e, 0x6e8e1e])
  | 4 => (22, [0x12d322, 0x1f1322, 0x22d322, 0x371322, 0x3f1322])
  | 5 => (21, [0x1bdf6, 0x11bdf6, 0x165df6, 0x1e5df6])
  | 6 => (20, [0x28412, 0x3c412, 0xa8412])
  | 7 => (20, [0x46e3e, 0x6ce3e, 0xace3e, 0xc6e3e, 0xece3e])
  | 8 => (20, [0x27342, 0x6a342, 0xa7342, 0xea342])
  | 9 => (20, [0x2b566, 0x79d66, 0xab566, 0xb9d66, 0xf9d66])
  | 10 => (20, [0xe53b, 0x6953b, 0x8e53b, 0xa953b, 0xe953b])
  | _ => (0, [])

private def group6 : Nat → Nat × List Nat
  | 0 => (20, [0x13dc8, 0x2f5c8, 0x93dc8, 0xaf5c8, 0xd3dc8])
  | 1 => (20, [0x3c47c, 0x5c47c, 0x6147c, 0xa147c, 0xbc47c, 0xe147c, 0xfc47c])
  | 2 => (20, [0x6e87, 0x33687, 0x46e87, 0x86e87, 0xb3687, 0xc6e87])
  | 3 => (20, [0xa2c8, 0x5d2c8, 0x6a2c8, 0x8a2c8, 0x9d2c8, 0xca2c8, 0xdd2c8, 0xea2c8])
  | 4 => (19, [0x1b67d, 0x2b67d, 0x45e7d, 0x5b67d, 0x65e7d, 0x7b67d])
  | 5 => (18, [0x9384, 0x29384, 0x2c384, 0x3c384])
  | 6 => (18, [0x64cf, 0x1fccf, 0x264cf, 0x2fccf, 0x3fccf])
  | 7 => (17, [0x770, 0xbf70, 0x1bf70])
  | 8 => (16, [0x919, 0x8119])
  | 9 => (15, [0x1fae, 0x43ae])
  | 10 => (14, [0x20a3, 0x24a3])
  | _ => (0, [])

private def group7 : Nat → Nat × List Nat
  | 0 => (14, [0x31b4, 0x3fb4])
  | 1 => (14, [0x96, 0x1a96])
  | 2 => (13, [0x1f2, 0xaf2])
  | 3 => (12, [0x21e, 0xa1e])
  | 4 => (12, [0x722, 0xb22, 0xf22])
  | 5 => (11, [0x1f6])
  | 6 => (10, [0x212])
  | 7 => (10, [0x33e])
  | 8 => (10, [0x1c2])
  | 9 => (9, [0x66])
  | 10 => (8, [0xbb])
  | _ => (0, [])

private def group8 : Nat → Nat × List Nat
  | 0 => (8, [0x88])
  | 1 => (8, [0xdc])
  | 2 => (8, [0x47])
  | 3 => (7, [0x68])
  | 4 => (7, [0x2d])
  | 5 => (6, [0x24])
  | 6 => (6, [0x3f])
  | 7 => (6, [0x0])
  | 8 => (5, [0x1])
  | 9 => (4, [0x2])
  | 10 => (3, [0x7])
  | _ => (0, [])

private def group9 : Nat → Nat × List Nat
  | 0 => (3, [0x0])
  | 1 => (2, [0x0])
  | 2 => (1, [0x1])
  | _ => (0, [])

def band (n : Nat) := match n/11 with
  | 0 => group0 (n%11)
  | 1 => group1 (n%11)
  | 2 => group2 (n%11)
  | 3 => group3 (n%11)
  | 4 => group4 (n%11)
  | 5 => group5 (n%11)
  | 6 => group6 (n%11)
  | 7 => group7 (n%11)
  | 8 => group8 (n%11)
  | 9 => group9 (n%11)
  | _ => (0, [])

def width (j : Nat) := (band j).1

def known (j z : Nat) := z%2^(width j)∈(band j).2

private instance (j z : Nat) : Decidable (known j z) := by unfold known;infer_instance

private def checkOne (j : Nat) :=
  width (j+1)≤width j ∧ (band j).2.all (fun z =>
    decide (known (j+1) (tick (11+j) z) ∧
      known (j+1) (tick (11+j) (z+2^(width j)))))=true

private theorem valid : ∀j : Fin 101,checkOne j.val := by
  unfold checkOne
  decide +kernel

private theorem visible : ∀j : Fin 102,0<width j.val ∧
    (band j.val).2.all (fun z => z.testBit 0 == goal j.val)=true := by decide +kernel

theorem noWider (l : n≤101) : width n≤35 := by
  have h : ∀j : Fin 102,width j.val≤35 := by decide +kernel
  exact h ⟨n,by omega⟩

theorem receipt (l : n≤101) (g : known n x) : x.testBit 0=goal n := by
  have h : 0<width n ∧ (band n).2.all (fun z => z.testBit 0 == goal n)=true :=
    visible ⟨n,by omega⟩
  have a := List.all_eq_true.mp h.2 _ g
  rw [Nat.testBit_mod_two_pow,decide_eq_true h.1,Bool.true_and] at a
  exact beq_iff_eq.mp a

theorem sameFront (e : x%2^35=y%2^35) (l : n≤101) (g : known n x) : known n y := by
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


theorem beginFront (e : x%2^35=0x6a24e6dc8) : known 0 x := by
  change x%2^35∈[0x6a24e6dc8]
  rw [e]
  decide

theorem later (h : known n x) (l : 0<n) (u : n≤101) (e : n%22=0) (b : Bool) :
    known n (replace x b) := by
  by_cases f : 27<width n
  · have g : ∀j : Fin 102,0<j.val → j.val%22=0 → 27<width j.val →
        (band j.val).2.all (fun z =>
          decide (known j.val (replace z true) ∧ known j.val (replace z false)))=true :=
      by decide +kernel
    have a := g ⟨n,by omega⟩ l e f
    have v : known n (replace (x%2^(width n)) true) ∧
      known n (replace (x%2^(width n)) false) :=
      of_decide_eq_true (List.all_eq_true.mp a _ h)
    unfold replace at v ⊢
    rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega : 27≤width n))] at v
    cases b
    · exact v.2
    exact v.1
  have w := lowerEq (show replace x b%2^27=x%2^27 by unfold replace;omega)
      (Nat.le_of_not_gt f)
  unfold known;rw [w];exact h

theorem idle (g : wide t x=true) (e : t%22=11) (a : y%2^35=replace x false) :
    wide t y=true := by
  have f := lowWide g
  rw [e] at f
  unfold replace at a
  rw [f] at a
  change allows (t%22) y=true
  rw [e]
  change wide 11 y=true
  rcases oneMore a with v|v
  · refine (sameWide (y:=low 11+2^27*symbol false) ?_ _).trans (by decide +kernel)
    rw [v];decide
  refine (sameWide (y:=low 11+2^27*symbol false+2^35) ?_ _).trans (by decide +kernel)
  rw [v];decide

theorem fired (g : wide t x=true) (e : t%22=11) (a : y%2^35=replace x true) :
    known 0 y := by
  have f := lowWide g
  rw [e] at f
  apply beginFront
  rw [a,replace,f]
  rfl

end Rule30.TideKernel.Watch.RepeatPort
