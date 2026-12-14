import Rule30.Crossing.SecondWord

/-!
A common terminal program with a 1900-site entry region and a
2661-site periodic left tail. It copies the three live states forever
to successive preloaded 11 packets, preserving both output bits.
-/
namespace Rule30.PhaseReader.Memory.Route.Waves.Dock
open Packet Plan.Packed Routing Strip
open Switch (Pair)

def ring : Nat := 0x1f86da92bb66708b838a8893f730eb0f589eed95d06b6fc73406337eb9316def7208cd558899cd35f13dcbd694a80a8d3fd3a28435c01e2695afa6154ecc187f91c3e1507750c838ef714259fde586a240d9cb85435c3bc54f94d963465c64d442360e8ed83f68f959312f34dd94706066206ac692b663c4e71afc29b5b7877b30824acac10e54bf383b2444868934fd2bbb7d544f6f2ed4c7d4a9e72d382af033290cba87ae8325a64c22b2dcd76d01c372895d895cdd0a4d2e0b3349b31abfbb49d0b2c5ba937d6897acc1792cca1b00836af6fda1c0c73289a761f1c89cc5db063982c683b38eb5e1859234138918dc1e130c52ddf67f210eb0b1e71c59fea93e9e37f8bf127b678e5bfd9bdd3cb027484482e5c9c57c8af3718ef2e48dd4b66435493a6f161207e0cc1d62ed972a92d484c3b9f63bd50acf1577ac63640dd6082a7d33d4b14c1fc3d8a03e
def dock : Nat := 0xed00765a9d053082aaee030fa98ae3577d1942e80e020cb8e217bd60067c101e47d9cd076cd2dfb5e78bb092c91fe33d8eb066bb010883ac4e716f4f3466158e06bd75312fe0f4376deb53279580ec2e682f8619262bbfedfd31baf1649b934b4fd7dc347ee366182711e15cad4330f1eb23aa5f24bd5da3ff2b1b79032cd38c45be475b55f04fc91af2ff0181d75225903ad50824dd51ba24f12c5a3b56525d2eab276406e8f1a90a61fe26c2a6ef01ee4730cecf95b6f93072073ed3c57fec0262af12db03825631da3c2aed0ab4dc74b41c0eaad021cc4b9bc460f4cda44343d5bda8015b8e14c1fc3d8a03e
private def cuts : List Nat := [25, 33, 42, 69, 85, 106, 145, 151, 155, 162, 172, 175, 183, 186, 200, 208, 221, 234, 246, 252, 263, 279, 282, 290, 311, 328, 337, 343, 350, 353, 356, 364, 372, 385, 396, 405, 415, 440, 451, 467, 470, 480, 489, 500, 525, 530, 533, 546, 556, 574, 579, 582, 585, 588, 596, 608, 626, 636, 650, 672, 682, 687, 694, 709, 738, 742, 747, 760, 763, 780, 800, 808, 817, 844, 860, 881, 920, 926, 930, 937, 947, 950, 958, 961, 975, 983, 996, 1009, 1021, 1027, 1038, 1054, 1057, 1065, 1086, 1103, 1112, 1118, 1125, 1128, 1131, 1139, 1147, 1160, 1171, 1180, 1190, 1215, 1226, 1242, 1245, 1255, 1264, 1275, 1300, 1305, 1308, 1321, 1331, 1349, 1354, 1357, 1360, 1363, 1371, 1383, 1401, 1411, 1425, 1447, 1457, 1462, 1469, 1484, 1513, 1517, 1522, 1535, 1538, 1555, 1575, 1583, 1592, 1619, 1635, 1656, 1695, 1701, 1705, 1712]

def ground : Row := fun i =>
  if i < -1900 then ring.testBit ((i+1900)%2661).toNat
  else dock.testBit (i+1900).toNat

theorem periodic (i : Int) (hi : i < -1900) : ground (i-2661) = ground i := by
  rw [ground,ground,if_pos (by omega),if_pos hi,
    show (i-2661+1900)%2661 = (i+1900)%2661 by omega]

private def sample := join 1 64 (ring >>> 2597) (join 1 2661 ring dock)

private theorem window : Has ground (-4625) 4641 sample := by
  have a : Has ground (-4625) 64 (ring >>> 2597) := by
    intro i hi
    rw [Nat.testBit_shiftRight,ground,if_pos (by omega),
      show ((-4625+(i:Int)+1900)%2661).toNat=2597+i by omega]
  have b : Has ground (-4561) 2661 ring := by
    intro i hi
    rw [ground,if_pos (by omega),show ((-4561+(i:Int)+1900)%2661).toNat=i by omega]
  have c : Has ground (-1900) 1916 dock := by
    intro i _
    rw [ground,if_neg (by omega),show (-1900+(i:Int)+1900).toNat=i by omega]
  exact a.append (b.append c)

private theorem early (i : Int) (lo : -4601 ≤ i) (hi : i < 0) :
    front ground 15 (i-24) = ground i := by
  have q := (window.after (m:=4601) 15 (by decide)).replace
    (m:=4601) (b:=sample >>> 24) (by decide) (by decide +kernel)
  have p := q (i+4601).toNat (by omega)
  rw [Nat.testBit_shiftRight,window _ (by omega),
    show -4625+↑(24+(i+4601).toNat)=i by omega,
    show -4625+↑(15:Nat)+↑(i+4601).toNat=i-24+↑(15:Nat) by omega] at p
  exact p.symm

private theorem repeated {t d : Nat} (small : 2*t ≤ d+15)
    (near : ∀ i : Int, -4601 ≤ i → i < 0 → front ground t (i-d) = ground i)
    (i : Int) (hi : i < 0) :
    front ground t (i-d) = ground i := by
  have ind (n : Nat) : ∀ j : Int, -n ≤ j → j < 0 → front ground t (j-d) = ground j := by
    induction n with
    | zero => intros;omega
    | succ n ih =>
      intro j lo hi
      by_cases e : -4601 ≤ j
      · exact near j e hi
      have old := ih (j+2661) (by omega) (by omega)
      have s := periodic (j+2661) (by omega)
      rw [show j+2661-2661=j by omega] at s
      rw [s,←old]
      let z := atSite ground (-2661)
      have h : front z t (j+2661-d) = front ground t (j+2661-d) := by
        apply light_cone
        intro k _ upper
        rw [show z k=ground (-2661+k) by rfl,show -2661+k=k-2661 by omega]
        exact periodic k (by omega)
      rw [show z=atSite ground (-2661) from rfl,Connect.local_eq,atSite,
        show -2661+(j+2661-d)=j-d by omega] at h
      exact h
  exact ind (-i).toNat i (by omega) hi

theorem cycle (i : Int) (hi : i < 0) : front ground 15 (i-24) = ground i :=
  repeated (t:=15) (d:=24) (by decide) (fun j lo hj => early j (by omega) hj) i hi

def terminal : Op := ⟨15,24,0xed0076,0⟩

def Ready (x : Row) (s : Pair) := Same x ground 0 ∧ Switch.bank x s.1 s.2 ∧ Live s
def shift (x : Row) (k : Nat) := atSite (front x (15*k)) (-24*k)
def before (x : Row) := atSite (front x 2) (-24)

private theorem present : terminal.Present ground := by
  have h : Has ground (-24) 24 (dock >>> 1876) := by
    intro i hi
    rw [Nat.testBit_shiftRight,ground,if_neg (by omega),
      show ((-24+(i:Int)+1900).toNat=1876+i) by omega]
  exact h.replace (by decide) (by decide +kernel)

private theorem safe : Protected terminal :=
  protects (bs:=[false,true,false,true,true,true,false]) (by decide) (by decide +kernel)

variable {x : Row} {s : Pair}

theorem turn (h : Same x ground 0) : Same (terminal.turn x) ground 0 := by
  have b := Op.Present.other present (y:=x) h
  intro i hi
  rw [safe b h i hi,Connect.turn_eq,atSite]
  change front ground 15 (-24+i) = _
  rw [show -24+i=i-24 by omega]
  exact cycle i hi

theorem Ready.preload (h : Ready x s) : Switch.bank (before x) true true := by
  have c := Op.Present.other present (y:=x) h.1
  have q := (c.after (m:=6) 2 (by decide)).replace (m:=6)
    (b:=Switch.packet true true) (by decide) (by decide +kernel)
  intro i hi
  rw [q _ hi,before,atSite,front]
  congr 1;change -(24:Int)+_+_=_;omega

theorem Ready.step (h : Ready x s) : Ready (terminal.turn x) s := by
  have c := Op.Present.other present (y:=x) h.1
  refine ⟨turn h.1,?_,h.2.2⟩
  rw [Connect.turn_eq]
  apply moved c h.2.1 (bs:=[true,true,true,true,true]) (by decide)
  obtain ⟨u,v⟩ := s
  have z := h.2.2
  unfold Live at z;revert z
  cases u <;> cases v <;> decide +kernel

theorem shifted (x : Row) (k : Nat) :
    shift x (k+1) = terminal.turn (shift x k) := by
  rw [shift,Connect.turn_eq,shift,Connect.local_eq,←combine]
  funext i
  rw [atSite,atSite,atSite]
  change front x (15*(k+1)) (-24*↑(k+1)+i) =
    front x (15*k+15) (-24*↑k+(-(24:Int)+i))
  rw [show 15*(k+1)=15*k+15 by omega]
  congr 1;omega

theorem shift_zero (x : Row) : shift x 0 = x := by funext i;simp [shift,atSite,front,run]

theorem Ready.all (h : Ready x s) (k : Nat) : Ready (shift x k) s := by
  induction k with
  | zero => rw [shift_zero];exact h
  | succ k ih => rw [shifted];exact ih.step

theorem returns (k : Nat) : Same (shift ground k) ground 0 := by
  induction k with
  | zero => rw [shift_zero];exact fun _ _ => rfl
  | succ k ih => rw [shifted];exact turn ih

def stop (n : Nat) : Int := -1964-2661*n

private theorem segment (n : Nat) : Has ground (stop (n+1)) 2725 sample := by
  induction n with
  | zero => exact fun i hi => window i (by omega)
  | succ n ih =>
    intro i hi
    rw [show stop (n+1+1)+i=stop (n+1)+i-2661 by unfold stop;omega,
      periodic _ (by unfold stop;omega)]
    exact ih i hi

set_option maxRecDepth 2000 in
private theorem checked : Sync.test 2725 sample 0 2421 cuts = true := by decide +kernel

/-- Invert three instructions together. Their total propagation time
and displacement equal exactly ten terminal steps. -/
theorem shield {n : Nat} (h : Same (stage x 3) ground (stop n)) :
    Same x ground (stop (n+1)) := by
  have e : Sync.Strip (Sync.slide ground 150) (Sync.slide ground 150) (Sync.slide x 150)
      (stop (n+1)) (stop n-240) := by
    refine ⟨?_,fun _ _ _ => rfl⟩
    intro i hi
    have a := returns 10 (i+240) (by unfold stop at *;omega)
    have b := h (i+240) (by omega)
    change front ground 150 (-240+(i+240))=_ at a
    change front x 150 (-240+(i+240))=_ at b
    rw [show -240+(i+240)=i by omega] at a b
    exact a.trans b.symm
  rw [show stop n-240=stop (n+1)+↑(2421:Nat) by unfold stop;omega] at e
  have p := Sync.check checked (segment n) (x:=ground) (y:=x) (l:=stop (n+1)) (by omega) e
  exact fun i hi => (p.same _ (by omega)).symm

end Rule30.PhaseReader.Memory.Route.Waves.Dock
