import Rule30.HiddenTileDrumRay

/-! Every ray whose bit reverses after p ticks has an earlier
conflict. A witness is found among the first 39 pairs of readings
at distance p. The search accounts for all 13 starting phases. -/
namespace Rule30.HiddenTile.Drum

def Reverses (x : Row) (r : Int) (p : Nat) :=
  ∀ t, run x (t+p) (r+↑(t+p))≠run x t (r+↑t)

def choice (p r : Nat) :=
  (0x1415d2083565810463cf0070c31c00030c028208a0972820c040305e00901230704a2c50050c410a38120c0c704114801300458704054f00074e20008320828204104308011a1c50454c02e118c18a1c12950c000338810204450514a08d2000cc18010330245a14504a4c43050451451014c00c018011738294040705e5491420d31c50033002823843810413071cb0450001c71d554000038e0c400408104c3c924b1480820452812453c320244808a3830c50c705114500404730308d00520218a1131011c73020c000508e04520808658104118f24c1031c11441402c51001451c10400000061881810902101562412453c21452833000030c50c04c10921420d32c30863040071c114000014e38218509c0470c754502300e0121c31c62c00001443804010410091c10460801041d24860802cb1596471430cd00b2431861020421c70830800020ce1841c704554000014e20028250840308d0490cf18038e0c21871c001500014b20520a1010410cc3cd3810411870055480001c428a4806030cb4511800810492820000830000053083055850454cf0071c104100024e38308200740a25e0090c25d10840830c14442c000a10410e0482031c10412000077161c10153c08c538800204834d08104618000c1561411533c000530828b0c10431010410c208109a1453404c800630c0092832180830c144410c08814214705300300900b30c0401051414d32052414c73c204c00808e0041c704554000014e2070832080040c104300f10904114f0802c52081811c705554000338e09c1040c314308d2c01401811570c230b4050451095040621cd1016c018218014e3821801c70450003040c73450830060c450514714200000014e00030430148510504b4c800408a28c0000c31430820454030834490c218a0871c11550000053880040471cc0830001423931001033811890c72c50880050452434c000218c00d10c20118b1412c51081450c104000930618808109a1451534c308330c1071c33400002c618a00a08e1420d31c50033007d62811583c39814480800883870c70470030003560410463c000020810740a1480090c10510820420413060802051484c448c2a014b1436461002820410430800020c820159004100f2411572021490c31ca0950000ca3803880c118704104f0001c450714010d0066ce1851410453c20413080004c47071cc55500014e380081041000000003000
    >>> (6*(13*p+r)))%64

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem opposite : ∀ p : Fin 91, ∀ r : Fin 13,
    let t := choice p.val r.val
    let u : Int := ↑r.val+↑t
    let v : Int := ↑r.val+↑(t+p.val)
    t<39 ∧ (p.val=16 ∨ p.val=32 → t<32) ∧
    field t (u-1)=false ∧ field (t+p.val) (v-1)=false ∧
    field t u=field (t+p.val) v := by decide +kernel

theorem window (p : Nat) (r : Int) :
    ∃ t, t<39 ∧ (p=16 ∨ p=32 → t<32) ∧ field t (r+↑t-1)=false ∧
      field (t+p) (r+↑(t+p)-1)=false ∧ field t (r+↑t)=field (t+p) (r+↑(t+p)) := by
  let k := (r%13).toNat
  let q := p%91
  have u : (↑k:Int)%13=r%13 := by unfold k;omega
  have z : q%91=p%91 := by unfold q;omega
  let s := choice q k
  obtain ⟨a,b,c,d,e⟩ := opposite ⟨q,by unfold q;omega⟩ ⟨k,by unfold k;omega⟩
  change s<39 at a
  change q=16 ∨ q=32 → s<32 at b
  change field s (↑k+↑s-1)=false at c
  change field (s+q) (↑k+↑(s+q)-1)=false at d
  change field s (↑k+↑s)=field (s+q) (↑k+↑(s+q)) at e
  refine ⟨s,a,fun g => b (by unfold q;omega),?_,?_,?_⟩
  · exact (congruent (by omega)).trans c
  · exact (congruent (by omega)).trans d
  exact (congruent (by omega)).trans (e.trans (congruent (by omega)))

theorem Until.lower {x : Row} {a : Path} {s t : Nat} {r : Int}
    (h : Until x a t) (l : s<t) (v : r≤↑(a t)-↑t)
    (g : field s (r+↑s-1)=false) :
    run x s (r+↑s)=field s (r+↑s) := by
  by_cases q : r=↑(a t)-↑t
  · exact h.atRay l q g
  have u : Until x a s := ⟨h.1,fun i z => h.2 i (by omega)⟩
  have y := h.distance (Nat.le_of_lt l)
  exact u.cut _ (by omega)

theorem Until.flip {x : Row} {a : Path} {p t : Nat} {r : Int} (h : Until x a t)
    (cycle : Reverses x r p) (v : r≤↑(a t)-↑t) :
    t<p+39 ∧ (p=16 ∨ p=32 → t<p+32) := by
  obtain ⟨u,l,b,c,d,e⟩ := window p r
  have short : t≤u+p := by
    apply Classical.byContradiction
    intro g
    exact cycle u ((h.lower (by omega) v d).trans
      (e.symm.trans (h.lower (by omega) v c).symm))
  omega

end Rule30.HiddenTile.Drum
