import Rule30.GridRevisitQuartLaunch

/-!
A single 278-site receiver for delays 0, 1, 2, 3 and at least 4.
For the last case only the first 68 idle pairs are required. The five
endings of the upper strip need no eastern continuation assumptions.
-/
namespace Rule30.Grid.Revisit.Quart.Face
open HiddenTile
open Holly.Home.Nine
open Buffer (idlePair)
open Rule30.Packet (Has)
open Ruler (frame)

abbrev Index := Fin 5

def wall := 0x12a4cc0d1c84936339758d905d093942fc29a0f72482eea25a600726e22c810ea1d857
def track := 0xcccdb98036656c03330e63b36366598eccdb966cdb0e56c33983396363999999b359999999998e60cccd8e666cd660db980e58d56363
def tone (t : Nat) := (track >>> (2*t))%4
def code (d : Index) : Holly.Value := [3,6,4,1,0][d.val]!
def route (d : Index) : Nat := [
  0x1d9d9d9dac0c084c41c48d488c0ce5cce5cece4ac448b7b7b7b75cd8549841dddddddd406404640e2c2a0c20aeaeaeaeb2321222053535353226062402032323232a02020210626242220a6a6a6a640c0c40040642460040c8c8c8ca8080808418989088829a9a9a993323122103b3b3b3b48180098839b0a91081b9b9b9bac0c048c81cd8d488c2fefefefd716352630e7d7e7d73cfafcfae79f5f9f5cfbebfbeb9ffffffff60c0c080c2262626254042400200484048418190919038b1a931873ebf3eb9e7d7e7d73efafefae7fffffffda32302230abababab5898908882bababab9322212220babababa40c0c090c32725222457d7d7d7ae4c4a44417d7d7d7c8181892186ce4ac448b7b7b7b75c585418415d5d5d5d646424440a6a6a6a64cc8c48840ecececed606040620c6c6844614f4f4f4eb9b0a91081b9b9b9bac0c048c81cd8d488c2fefefefd716352630e7d7e7d73cfafcfae79f5f9f5cf3ebf3eb9e7d7e7d73cfafcfae7df5fdf5cffffffffb46460446157575756b01121110514350430c5d5c5d53cdadcdac4cc5ccc5ce4e4a4448afafafaf5c98948882fafafaf9030312430d1c9588906f2e6f2e74725632473ebf3eb9e7d7e7d73cf2fcf2e4ce4cce4cccc48c448bbbbbbbb5858d098c39f1f9f1ce2eae2ea9e696e69626626662662624222455d5d5d5ac4c4844415d5d5d5c9991891185dddddddac0c484c41c58d498c39f5f9f5cf3ebf3eb9f7d7f7d73fffffffed1918111855d5d5d5ac4c4844414d4d4d4c9991891081d9d9d9dac0c084c41cd8d488c2fefefefd716352630e7d7e7d73efafefae7fffffffda32302230abababab58d8d088c2bebebebd716352230379737973a392b19239f5f9f5cfbebfbeb9ffffffff68c8c088c2aeaeaead636342230afafafaf5cd8d488c2fefefefd716352630e7d7e7d73cfafcfae79f5f9f5cfbebfbeb9ffffffff68c8c088c2aeaeaead626242220aeaeaeae4cc8c488c2eeeeeeed606242620e2c6a4c61cfafcfae79f5f9f5cfbebfbeb9ffffffff68c8c088c2aeaeaead626242220aeaeaeae4c88848882eaeaeae9030302430c9c9488915f5f5f5eb9b1a91185fdfdfdfa068624861a392b19239f5f9f5cf3ebf3eb9e7d7e7d73cfafcfae4de5cde5ce8e4ac648e7d7e7d73efafefae7fffffffda32302230abababab58d8d088c2bebebebd736352230b7b7b7b75c585418415d5d5d5d646424440aeaeaeae4040c400c26604620419999999ac4c084c00cccccccc80120012064602460066666666400908090303020310636342230afafafaf5cd8d488c2fefefefd736352630,
  0x66422442066666666b03021300332312230bbbbbbbb58189098838b1a931873ebf3eb9e7d7e7d73cfafcfae7df5fdf5cffffffffb02060006103030302a00120000000200420c0c0408000c0c080c22624222455d5d5d5ac4c4844414d4d4d4c98908910819899989989890889157575756b03121110514352430e595e59526f246f244242461246ce4ac448bfbfbfbf5450d490c39657965499c919c9119091809173737372a02121210706252620e6d6e6d62662e662e72725222453d3d3d3a068624020121230923672562245fdfdfdfa068624861a392b19239f5f9f5cf3ebf3eb9e7d7e7d73cfafcfae4de5cde5ce8e4ac648e7d7e7d726f2e6f2e74725632473ebf3eb9e7d7e7d73efafefae7fffffffda12302230238323833330231020cccccccd60602060046460446157575756b1b1a111857d7d7d7ae6c6a44617f7f7f7eb8b1a931873ebf3eb9f7d7f7d73fffffffed1918111855d5d5d5ac4c4844415d5d5d5c9911091105d5d5d5d20606048619392911229e9e9e9d7361522103737373758180819031b1a111857d7d7d7ae044a4440652c652c54425402408ca88ca9d8c8588817d7d7d7c81818921868c4ac448339733973b392b1122fefefefd716352630e7d7e7d72672e672e7672562245fdfdfdfae2c6a4c61cfafcfae79f5f9f5cfbebfbeb9ffffffff68c8c088c2aeaeaead626242220a6a6a6a644c0c48040e4e4e4e5404042420e4c4a44417d7d7d7c8181892186ce4ac448bfbfbfbf5c58d498c39f5f9f5cf3ebf3eb9e7d7e7d73cfafcfae7df5fdf5cffffffffb060604061131211122aeaeaead414340030058505853b180b1801d9d9d9d904240424080c808c81c585498419d5d9d5c93c393c39d1c158c10ce2ece2e78f0f8f0c88ca88ca9d8c8588816d6d6d6c8081882082ca0ac008353535355490149001d1d1d1d1040400240c0c8488000c0c490c3672562245fdfdfdfae2c6a4c61cfafcfae7df5fdf5cffffffffb4246044604706470664604420409898989ac8c0488004c4c4c4c981008100090909092084008000001000903230122001313131320040004818181008001818101854d4d4d4a80848404009084908343216320736b736b16717671724706470666604620419999999ac4c084c00cccccccc80120012064602460066666666400908090303020310636342230afafafaf5cd8d488c2fefefefd736352630,
  0x14d4d4d4c9991891081d9d9d9da40c004c41cd8548840dcdcdcdd606024640e6c6a44616f6f6f6eb9b0a93083bbbbbbbac0c848c81c58d498c39f5f9f5cf3ebf3eb9f7d7f7d73fffffffed1918111855d5d5d5ac6c6844615f5f5f5ea8a1a80180aca8aca9d0c858c81cd2dcd2c4cc4ccc4cc4c484448abababab58188008801a18120804a484248c1c948c91cf8fcf8e717571754f24a724a1331233122121210122262626254002400208084808418189098838b1a931873ebf3eb9e7d7e7d726f2e6f2e74725632473ebf3eb9f7d7f7d73bbbbbbbad1908110811919191ac0c0804000c0c0c0c9000100204002400200084008418181018011918111855d5d5d5ac6c6844615f5f5f5eb9b1a91185fdfdfdfae2c6a4c61cfafcfae79f5f9f5cf3ebf3eb9e7d7e7d73cb2bcb2a4de48de4884848c248d9c9588917f7f7f7e81a18921868e4ac648e7d7e7d73cfafcfae7df5fdf5ceeeeeeeeb46420442046464646b0300110013031201019191919501010108313121110575757572060620061331231020ecececed606040620c2c6844604f0e4f0e74705630433abb3ab9e7c7e7c738bab8baa79b5b9b58b3abb3ab9238723873b382b1020dcdcdcdd606020640c6c6844615f5f5f5eb9b1a91185bdbdbdba62c220c20a6a6a6a6b03210200030302430c9c9488915f5f5f5eb9b1a91185fdfdfdfae2c6a4c61cfafcfae79f5f9f5cf3ebf3eb9f7d7f7d73bbbbbbbac1818000804848400809090809113131312a02120010024202420c0c840c81858d098c39f1f9f1ce2eae2ea9e6d6e6d62662e662e72725222457d7d7d7ae6c6a44616f6f6f6e98b08830829a9a9a9ac0c8088000c0c49041652560244ecececea008420841a180b180198599858b3a1b3a19058505853b180b1801d9d9d9d9002404240c0c048c81cd8d488c2dedededd7161506105757575759190911029a9a9a990301120100109100912302210204c4c4c4d60602040006060606480000010200120000000200420c08048800040c400c26604620419999999ac4c084c00cccccccc80120012064602460066666666400908090303020310636342230afafafaf5cd8d488c2fefefefd736352630,
  0xcc4ccc4cc4c484448abababab58989088829a9a9a99030112010010910091330231020cccccccd62604260066666666400908090303021310736352230b7b7b7b75cd8549841dddddddd406404640e2c2a0c20aeaeaeaeb02212220514350430c595c5952652465244042440244cc08c40833333333501800180109090909200420000000400841818081000181818190020000408480840004848484889000900018181818204000480080908010202121210706252620e6d6e6d62662e662e72725222457d7d7d7ae6c6a44617f7f7f7e80a18821868e0a86085757575759190911029a9a9a993321122103333333358180818011918111855d5d5d5ac6c6844614f4f4f4eb9b0a91081b9b9b9bac0c048c81cd8d488c2fefefefd716352630e7d7e7d73efafefae777777775a32102210232323235818000800181810080484840488989898950008000800210020004200420000480048189810980199999999002400240c0c008c00cc8c48840ecececed606040620c2c6844604f0e4f0e7470543042babababac0c8488800d0c490c34725632473ebf3eb9e7d7e7d73efafefae7fffffffd8103000308181088104606460662604220411919191ac0c0044000c0c40040242440040484880080909180103212301226666666500420042040c000c008c84088408c8c8c8d60600020006060402012121212a000000104042400000404048419190911029a9a9a993323122103b3b3b3b58181098839b1a91185fdfdfdfae2c6a4c61cfafcfae79f5f9f5cfbebfbeb9ffffffff68c8c088c2aeaeaead602242220a286a08618bab8baa79a5b9a5899899989989890889157575756b0b1a111813c393c39d1c158c10ce2ece2e78f0f8f0c88ca88ca9d0c8588806d2c6d2c40524412468e0ac6086717671724706470666604620419999999ac4c084c00cccccccc80120012064602460066666666400908090303020310636342230afafafaf5cd8d488c2fefefefd736352630,
  0x31a9b1a99218521853a300b1000cc58cc58a4a4a40488d8d8d8d44508400805640564084040c240d08858880652c652c5452540244acacacaa00842080010803080141214120626a626a16616661624606460660604020401818181ac00040000040800080060006008c000c00030303030400000900000010020400040020800480040010901083020212106162522203786378621292308214525612472caf2ca9379237922121230923672562245bdbdbdba068224820a292a0923175717549b4b1b4b1014910491a382b18219c5d9c5c91c191c1991811081026262626b0201020001030003089810881046464646b0302010003030303240000008101090000000101210606024440a686a40617b7b7b7aa82129210724a724a13312331221212101222624222455d5d5d5a8686840614b4b4b4a81210800004040c2005848580817979797881810921068c42c440339633962a212b0120c654c654e8e42c4403796379621292309234725632473ebf3eb9f7d7f7d73bbbbbbbad1908110811919191a40c0004000c040804084848485404042000240424041616161608101002000424040000808084818190111001a18920804a48c248d1c958c91cfafcfae79f5f9f5c99cb99cb9d1c9588906f2e6f2e74725632473ebf3eb9e7d7e7d73cfafcfae79f5f9f5cfbebfbeb9ffffffff60c0c080c226262625400240020008400841818009801991891081d9d9d9dac0c084c41cd8d488c2fefefefd716352630e7d7e7d73cfafcfae79f5f9f5cfbebfbeb9ffffffff68c8c088c2aeaeaead636342230a7a7a7a75cd8548840dcdcdcdd606024640e6c6a44617f7f7f7ea8a1a921872eaf2ea9379637962a292b0923965796549bc91bc91090918491b392b1122fefefefd736352630][d.val]!

def wait (d : Index) := 17*d.val
def budget (d : Index) := 217-wait d
def pre : Nat → Nat
  | 0 => wall
  | t+1 => (HiddenTile.tick (2^278*idlePair t+pre t))%2^278

def beginBits (d : Index) := if d.val=4 then pre (wait d) else 2^278*0xad4+pre (wait d)
def beginSize (d : Index) : Nat := if d.val=4 then 278 else 278+13
def endBits (d : Index) := Holly.data (Holly.entry (code d))
def endSize (d : Index) := Holly.width (Holly.entry (code d))

def trace (d : Index) : Nat → Nat → Nat → Nat → Nat → Bool
  | 0,n,a,_,_ => decide (endSize d≤n) && Rule30.Packet.agree (endSize d) a (endBits d)
  | t+1,n,a,m,c =>
    let k := c &&& 7
    let u := (c >>> 3) &&& 4294967295
    decide (2≤n ∧ a%4=tone (216-t)) &&
      (Edge.pass n a m k u && trace d t (n-2+k) (Plan.Packed.update 1 a) u (c >>> 35))

set_option maxRecDepth 16000
set_option exponentiation.threshold 600
set_option maxHeartbeats 30000000
set_option Elab.async false

private theorem warm : ∀ t : Fin 68, pre t%4=tone t := by decide +kernel

private theorem samePrefix : ∀ i : Fin Pace.seam.count,
    13≤Pace.seam.width i ∧ Pace.seam.value i%2^13=0xad4 := by decide +kernel

def Fits (d : Index) := trace d (budget d) (beginSize d) (beginBits d) 4294967295 (route d)=true

private theorem zero : Fits 0 := by unfold Fits;decide +kernel
private theorem one : Fits 1 := by unfold Fits;decide +kernel
private theorem two : Fits 2 := by unfold Fits;decide +kernel
private theorem three : Fits 3 := by unfold Fits;decide +kernel
private theorem four : Fits 4 := by unfold Fits;decide +kernel

theorem checked (d : Index) : Fits d := by
  rcases d with ⟨i,h⟩
  rcases show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 by omega with rfl|rfl|rfl|rfl|rfl
  · exact zero
  · exact one
  · exact two
  · exact three
  exact four

variable {x : Row} {d : Index} {n p m c t s : Nat}

theorem prefixLaw (q : Edge.Prefix x n p m) (h : trace d t n p m c=true)
    (z : s+t=217) :
    Has (frame x t) 0 (endSize d) (endBits d) ∧
    ∀r, r<t → Strip (frame x r) 0 2 (tone (s+r)) := by
  induction t generalizing x n p m c s with
  | zero =>
    rw [trace,Bool.and_eq_true,decide_eq_true_eq] at h
    rw [Ruler.origin]
    exact ⟨q.fixed.replace h.1 h.2,fun _ l => False.elim (by omega)⟩
  | succ t ih =>
    rw [trace,Bool.and_eq_true,decide_eq_true_eq,Bool.and_eq_true] at h
    obtain ⟨u,v⟩ := ih (s:=s+1) (q.step h.2.1) h.2.2 (by omega)
    constructor
    · rw [Nat.add_comm,Ruler.add]
      exact u
    intro r l
    cases r with
    | zero =>
      rw [Ruler.origin,Nat.add_zero,show s=216-t by omega]
      have g : Strip x 0 n p := fun i hi => (q.fixed _ hi).symm
      exact g.trim h.1.1 h.1.2
    | succ r =>
      rw [Nat.add_comm r,Ruler.add,show s+(1+r)=s+1+r by omega]
      exact v _ (by omega)

def clamp (d : Nat) : Index := ⟨min d 4,by omega⟩
def Loaded (x : Row) (u : Nat) := Strip x 0 278 wall ∧ Threshold.Delay x 278 u

variable {u : Nat}

theorem small (t : Nat) : pre t<2^278 := by
  cases t with
  | zero => decide
  | succ t => exact Nat.mod_lt _ (by decide)

theorem Loaded.lower (h : Loaded x u) (l : t≤wait (clamp u)) :
    Strip (frame x t) 0 278 (pre t) := by
  induction t with
  | zero =>
    rw [Ruler.origin]
    exact h.1
  | succ t ih =>
    have a := ih (by omega)
    have b : t<17*u := by unfold wait clamp at l;dsimp only at l;omega
    have y := Pace.join (l:=278) a (h.2.1 t b) (small t)
    exact y.next.trim (by decide) rfl

theorem Loaded.start (h : Loaded x u) :
    Has (frame x (wait (clamp u))) 0 (beginSize (clamp u)) (beginBits (clamp u)) := by
  have g := h.lower (Nat.le_refl _)
  unfold beginSize beginBits
  split
  · exact fun i l => (g _ l).symm
  rename_i z
  have e : wait (clamp u)=17*u := by
    unfold wait clamp at *
    dsimp only at *
    omega
  have w : Pace.seam.On (frame x (wait (clamp u))) 278 := by rw [e];exact h.2.2
  obtain ⟨i,lo,v⟩ := w
  have b := samePrefix ⟨i,lo⟩
  have q := Pace.join (l:=278) g (v.trim b.1 b.2) (small _)
  exact fun i l => (q _ l).symm

theorem Loaded.final (h : Loaded x u) :
    Has (frame x 217) 0 (endSize (clamp u)) (endBits (clamp u)) ∧
    ∀t, t<217 → Strip (frame x t) 0 2 (tone t) := by
  have w : wait (clamp u)≤68 := by unfold wait clamp;dsimp only;omega
  have z : wait (clamp u)+budget (clamp u)=217 := by unfold budget;omega
  obtain ⟨a,b⟩ := prefixLaw (Edge.begin h.start) (checked (clamp u)) z
  rw [←Ruler.add,z] at a
  refine ⟨a,?_⟩
  intro t l
  by_cases c : t<wait (clamp u)
  · exact (h.lower (by omega : t≤wait (clamp u))).trim (by decide) (warm ⟨t,by omega⟩)
  obtain ⟨r,e⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt c)
  rw [e,Ruler.add]
  exact b _ (by omega)

end Rule30.Grid.Revisit.Quart.Face
