import Rule30.CompassChainReport
import Rule30.CompassTable

/-!
One five-command compiler for arbitrary pairs of Boolean gates.
The choice of initial word and the encodings of A, B and C depend
only on the two truth tables. Each encoder is a unary map. The
intermediate value is always a literal cell in both computations.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Port.Wake.Write.Chain
set_option maxRecDepth 40000
set_option maxHeartbeats 120000000
set_option Elab.async false

structure Device where
  word : Nat
  first : Fin 16
  second : Fin 16

def Device.Ok (z : Device) := Valid z.word (apply2 z.first) (apply2 z.second)

-- The only large calculations. Each row covers both choices of
-- the first sample instruction and all three independent input bits.

def device : Fin 8 → Device
  | 0 => ⟨1886975,7,7⟩
  | 1 => ⟨29970,7,13⟩
  | 2 => ⟨308532,7,9⟩
  | 3 => ⟨124535,14,10⟩
  | 4 => ⟨7533,6,11⟩
  | 5 => ⟨14823,6,13⟩
  | 6 => ⟨326553,6,9⟩
  | 7 => ⟨2178610,6,10⟩

private theorem row0 : (device 0).Ok := by
  unfold Device.Ok Valid
  decide +kernel

private theorem row1 : (device 1).Ok := by
  unfold Device.Ok Valid
  decide +kernel

private theorem row2 : (device 2).Ok := by
  unfold Device.Ok Valid
  decide +kernel

private theorem row3 : (device 3).Ok := by
  unfold Device.Ok Valid
  decide +kernel

private theorem row4 : (device 4).Ok := by
  unfold Device.Ok Valid
  decide +kernel

private theorem row5 : (device 5).Ok := by
  unfold Device.Ok Valid
  decide +kernel

private theorem row6 : (device 6).Ok := by
  unfold Device.Ok Valid
  decide +kernel

private theorem row7 : (device 7).Ok := by
  unfold Device.Ok Valid
  decide +kernel

theorem certified : ∀ i : Fin 8, (device i).Ok
  | 0 => row0
  | 1 => row1
  | 2 => row2
  | 3 => row3
  | 4 => row4
  | 5 => row5
  | 6 => row6
  | 7 => row7

/-- A two-bit code gives the outputs at false and true. -/
def one (m : Nat) (x : Bool) := m.testBit x.toNat

structure Recipe where
  slot : Fin 8
  left : Nat
  right : Nat
  invert : Bool
  fresh : Nat
  output : Bool

def unpack (n : Nat) : Recipe :=
  ⟨⟨n%8,Nat.mod_lt _ (by decide)⟩, n/8%4, n/32%4, n.testBit 7, n/256%4, n.testBit 10⟩

/-- Indexed by the two four-bit tables. Reproduce with
    python3 scanner_chain.py --recipes. Checked exhaustively below. -/
def grid : List (List Nat) :=
  [[1144,1401,1657,888,1400,259,378,632,1656,634,515,376,1912,633,377,120],
   [1192,1449,1705,936,1448,467,426,680,1704,682,723,424,1960,681,425,168],
   [1224,1481,1737,968,1480,435,458,712,1736,714,691,456,1992,713,457,200],
   [1136,1393,1649,880,1392,267,370,624,1648,626,523,368,1904,625,369,112],
   [1200,1457,1713,944,1456,459,434,688,1712,690,715,432,1968,689,433,176],
   [1112,1369,1625,856,1368,291,346,600,1624,602,547,344,1880,601,345,88],
   [1876,1365,1621,84,1620,343,342,340,1364,598,599,596,1108,597,341,852],
   [1104,1361,1617,848,1360,299,338,592,1616,594,555,336,1872,593,337,80],
   [1232,1489,1745,976,1488,427,466,720,1744,722,683,464,2000,721,465,208],
   [1844,1333,1589,52,1588,311,310,308,1332,566,567,564,1076,565,309,820],
   [1080,1337,1593,824,1336,323,314,568,1592,570,579,312,1848,569,313,56],
   [1072,1329,1585,816,1328,331,306,560,1584,562,587,304,1840,561,305,48],
   [1128,1385,1641,872,1384,275,362,616,1640,618,531,360,1896,617,361,104],
   [1096,1353,1609,840,1352,307,330,584,1608,586,563,328,1864,585,329,72],
   [1064,1321,1577,808,1320,339,298,552,1576,554,595,296,1832,553,297,40],
   [1040,1297,1553,784,1296,371,274,528,1552,530,627,272,1808,529,273,16]]

def compilePair (g f : Fin 16) :=
  unpack (((grid[g.val]?.getD [])[f.val]?).getD 0)

def Recipe.realizes (r : Recipe) (g f : Fin 16) :=
  let z := device r.slot
  (∀ a b : Bool, (apply2 z.first (one r.left a) (one r.right b) ^^ r.invert) = apply2 g a b) ∧
  (∀ v c : Bool, (apply2 z.second v (one r.fresh c) ^^ r.output) = apply2 f v c)

theorem recipes : ∀ g f : Fin 16, (compilePair g f).realizes g f := by
  unfold Recipe.realizes
  decide +kernel


def Recipe.row (r : Recipe) (a b c : Bool) (m : Nat := 0) : Row :=
  source (device r.slot).word (one r.left a) (one r.right b) r.invert (one r.fresh c) r.output m

def Works (r : Recipe) (g f : Gate) :=
  ∀ (a b c : Bool) (m : Nat),
    let x := r.row a b c m
    run x 953 296 = one r.left a ∧
    run x 3587 296 = one r.right b ∧
    run x 6221 296 = g a b ∧
    run x 8855 296 = one r.fresh c ∧
    run x 11489 296 = f (g a b) c ∧
    (∀ v, let z := applyBit (run x 6221) 296 v
      run z 2634 296 = one r.fresh c ∧ run z 5268 296 = f v c)

theorem Recipe.works {r : Recipe} {g f : Fin 16} (e : r.realizes g f) :
    Works r (apply2 g) (apply2 f) := by
  intro a b c m
  have h := certified r.slot
  unfold Device.Ok at h
  have p := h.measured (one r.left a) (one r.right b) r.invert (one r.fresh c) r.output m
  dsimp only at p
  rw [e.1 a b,e.2] at p
  refine ⟨p.1,p.2.1,p.2.2.1,p.2.2.2.2.1,p.2.2.2.2.2.1,?_⟩
  intro v
  have t := h.causal (one r.left a) (one r.right b) r.invert (one r.fresh c) r.output v m
  dsimp only at t
  rw [e.2] at t
  exact t

/-- All 256 combinations, uniformly in A, B and C. -/
theorem compiler (g f : Gate) : Works (compilePair (code g) (code f)) g f := by
  have ext (u : Gate) : apply2 (code u)=u := by
    funext a b
    exact code_eq u a b
  have h := Recipe.works (recipes (code g) (code f))
  rw [ext g,ext f] at h
  exact h

/-- The same 5,269-cell detector recognizes exactly the true final
answers. It ignores all earlier ones and can be watched forever. -/
theorem detected (g f : Gate) (a b c : Bool) (t : Nat) :
    let r := compilePair (code g) (code f)
    finalGate.fires (run (r.row a b c 2) t) ↔ t=11489 ∧ f (g a b) c=true := by
  let r := compilePair (code g) (code f)
  have e := reports (device r.slot).word (one r.left a) (one r.right b)
    r.invert (one r.fresh c) r.output t
  change finalGate.fires (run (r.row a b c 2) t) ↔ t=11489 ∧ run (r.row a b c 2) 11489 296=true at e
  rw [(compiler g f a b c 2).2.2.2.2.1] at e
  exact e

end Rule30.Rotor.Front.Pair.Compass.Port.Wake.Write.Chain
