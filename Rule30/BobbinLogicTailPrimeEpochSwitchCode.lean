import Rule30.BobbinLogicTailPrimeEpochCascadeBoard

/-!
One selector, two independent counters, a marker and a work bit.
The two headers put the same seven register cells immediately after
a 23-cell program. A kernel check runs all 256 inputs in parallel.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
namespace Field.Pair.Prime.Epoch.Half.Memory.Switch
open Program.Stream
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter

set_option Elab.async false
set_option maxHeartbeats 24000000
set_option maxRecDepth 36000

def header (back : Bool) := if back then 6562241 else 2204233
def flags (back : Bool) := if back then 0xc0e3f3d0 else 0x7ac0e953

def gates (back : Bool) := if back then 0x728ab7a23062f54a else 0x36f39acf006fac53

def higher (back : Bool) :=
  if back then 0x9ed4a150f46eeac25c98dda23622963 else 0x67484f70e86c161bc72a679a480e3ef1

abbrev Pair := Bool × Bool

structure State where
  select : Bool
  left : Pair
  right : Pair
  mark : Bool
  work : Bool
  deriving DecidableEq

def read (s : Tape) : State := ⟨s 0,(s 2,s 3),(s 1,s 4),s 5,s 6⟩
def bits (v : State) : Nat :=
  v.select.toNat + 2*v.right.1.toNat + 4*v.left.1.toNat +
    8*v.left.2.toNat + 16*v.right.2.toNat + 32*v.mark.toNat + 64*v.work.toNat

def toggle (back : Bool) (v : State) := (higher back).testBit (bits v)

def count (back : Bool) (d : Pair) : Pair := (!d.1,d.2 ^^ (d.1 ^^ back))
def number (d : Pair) : Nat := d.1.toNat + 2*d.2.toNat

theorem count_mod (back : Bool) (d : Pair) :
    number (count back d)=(number d + (if back then 3 else 1))%4 := by
  rcases d with ⟨a,b⟩
  decide +revert +kernel

def next (back : Bool) (v : State) : State :=
  let right := v.select ^^ back
  ⟨v.select ^^ (!back),if right then v.left else count back v.left,
    if right then count back v.right else v.right,
    v.mark ^^ (flags back).testBit (bits v % 32),
    v.work ^^ (gates back).testBit (bits v % 64)⟩

def load (back : Bool) (s : Tape) := Rec.concat (header back).testBit 23 s

namespace Packed

def words (width : Nat) (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i+1 => words width f i ||| (f i <<< (width*i))

def walk (width size w : Nat) : Nat → Nat
  | 0 => w
  | k+1 => batch width size clock.reverse (walk width size w k)

theorem transfer {width size i : Nat} (hw : 2≤width) (hi : i<size) (k w : Nat) :
    Same width (take width i (walk width size w k)) (age k (take width i w)) := by
  induction k with
  | zero => exact fun _ _ => rfl
  | succ k ih =>
    rw [walk,Memory.step]
    exact (batch_ok hw hi _ _).trans (fillLocalMany ih _)

private theorem plus (m n w j k : Nat) :
    walk m n w (j+k)=walk m n (walk m n w j) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.add_succ,walk,ih] <;> rfl

theorem four {m n w a b c z : Nat} (p : walk m n w 128=a) (q : walk m n a 128=b)
    (r : walk m n b 128=c) (s : walk m n c 128=z) : walk m n w 512=z := by
  rw [show 512=128+128+128+128 by decide,plus m n w (128+128+128) 128,
    plus m n w (128+128) 128,plus m n w 128 128,p,q,r,s]

end Packed

private def lanes (output : Bool) := Packed.words 31 (fun i =>
  let back := i.testBit 7
  let v := read i.testBit
  header back ||| (bits (if output then next back v else v) <<< 23) |||
    ((output && toggle back v).toNat <<< 30)) 256

private def lane (back : Bool) (v : State) := bits v+128*back.toNat

private def unpack (z : Nat) (back : Bool) (v : State) :=
  take 31 (lane back v) z

private theorem fit (back : Bool) (v : State) : lane back v<256 := by
  rcases v with ⟨a,⟨b,c⟩,⟨d,e⟩,f,g⟩
  decide +revert +kernel

private theorem check : ∀ (output back a b c d e f g : Bool),
    let v : State := ⟨a,(b,c),(d,e),f,g⟩
    let s := unpack (lanes output) back v
    ((lanes output >>> (31*lane back v))%2^23=header back) ∧
    read (drop s 23)=(if output then next back v else v) ∧
    s 30=(output && toggle back v) := by
  decide +kernel

/-- Splitting the kernel replay into four 128-beat equalities bounds its stack use. -/
private def mark1 : Nat :=
  0x5c54383b58a8706df150e08c62a1c1d9c543835d8a87076f150e0b662a1c1cdc54382a58a87067f150e0e862a1c191c543820d8a8707cf150e0d262a1c195c54382158a87049f150e0d462a1c1c9c543823d8a87072f150e0de62a1c11dc54382858a87063f150e0d062a1c101c543826d8a87078f150e0ba62a1c1e5c54382758a87055f150e09c62a1c179c543829d8a8704ef150e0e662a1c16dc54383e58a8705ff150e0b862a1c171c543824d8a87044f150e08262a1c175c54383d58a87051f150e0c462a1c169c54383fd8a8704af150e0ce62a1c1bdc54382c58a8705bf150e0c062a1c161c543832d8a87060f150e0ea62a1c145c54383358a8705df150e0ac62a1c119c54383dd8a87066f150e09662a1c10dc54382258a87057f150e0c862a1c151c543828d8a8706cf150e0b262a1c1d5c54383958a87079f150e0b462a1c189c54382bd8a87042f150e0fe62a1c1ddc54383058a87053f150e0b062a1c141c54382ed8a87048f150e0da62a1c1a5c54382f58a87065f150e0bc62a1c1b9c543821d8a8705ef150e0c662a1c1adc54383658a8706ff150e09862a1c1b1c54382cd8a87054f150e0e262a1c135c54382558a87061f150e0a462a1c129c543837d8a8707af150e0ee62a1c17dc54383458a8706bf150e0a062a1c121c54383ad8a87050f150e08a62a1c1810b4493181689255c2d124b905a249650b4492f01689278c2d124b305a249490b4493a81689263c2d124bd05a249ed0b4493001689256c2d1249705a249910b4493381689261c2d124e105a249550b4492d01689274c2d124eb05a249590b4493881689257c2d124c505a2499d0b449220168926ac2d1248f05a249a10b449258168925dc2d1248905a249c50b4492301689250c2d124a305a249a90b449368168925bc2d124ad05a2490d0b449240168924ec2d124a705a249b10b4492781689249c2d1249105a249750b449310168927cc2d124bb05a249b90b449248168924fc2d124d505a2497d0b4492601689252c2d124ff05a249c10b4493981689245c2d124d905a249a50b4493701689248c2d124d305a249090b4493281689273c2d1249d05a249ad0b4492801689246c2d124f705a249d10b4492b81689251c2d124c105a249950b4492501689264c2d124cb05a249190b4492081689267c2d124a505a249dd0b4492a0168925ac2d124af05a249e10b4492d8168924dc2d124e905a249050b4493b01689260c2d124c305a249e90b4493e8168924bc2d1248d05a2494d0b4493c0168925ec2d124c705a249f10b4493f81689279c2d124b105a249b50b449390168926cc2d1249b05a249f90b4493c8168927fc2d124b505a2493d0b4492e01689262c2d124df05a249
private def mark2 : Nat :=
  0x34284382ae508704d8a10e0e29421c1a828438316508704e8a10e09c9421c11c2843839e50870638a10e0c69421c1a02843836650870608a10e0b89421c1c42843820e50870798a10e0fa9421c1382843823650870528a10e0c49421c16c284383be50870478a10e0be9421c1b028438246508704c8a10e0e09421c154284382ee50870458a10e0d29421c188284382d650870468a10e0ec9421c13c2843835e508706b8a10e0b69421c1402843832650870488a10e0889421c1a42843834e50870518a10e0ca9421c198284383f6508705a8a10e0f49421c14c2843837e508706f8a10e08e9421c1d02843830650870448a10e0909421c1742843822e508705d8a10e0829421c1e828438296508707e8a10e0fc9421c1dc2843821e50870538a10e0e69421c160284382e650870708a10e0d89421c1042843838e50870498a10e09a9421c178284382b650870628a10e0a49421c12c2843833e50870578a10e09e9421c170284382c6508705c8a10e0809421c1142843826e50870558a10e0b29421c1c82843835650870768a10e08c9421c1fc284382de508705b8a10e0969421c180284382a650870588a10e0e89421c164284382ce50870618a10e0aa9421c1d828438376508706a8a10e0949421c10c284383fe508707f8a10e0ae9421c1102843838650870548a10e0f09421c116134492ae268924f04d124d689a2497a13449206268925c04d1248c89a2497e134493fe268927104d124ba89a2493213449296268925204d124b089a249a6134492ce268927304d124ee89a2498a134493a6268926004d124c489a2498e1344939e268926d04d1248289a249c213449236268924e04d124f889a249761344926e268927704d1248689a2491a134492c6268925404d124dc89a2495e134493be268927904d124ca89a24992134493d6268924a04d1248089a249c61344920e268926b04d124be89a2496a13449266268926804d124d489a2492e134492de268924504d124b289a2496213449276268925604d1248889a249561344932e268925f04d124b689a2493a13449386268926c04d124ac89a249be1344937e268924104d1249a89a2497213449216268924204d1249089a249e61344934e268924304d124ce89a2494a13449326268925004d124e489a2494e1344931e268927d04d124e289a24902134493b6268925e04d124d889a24936134493ee268926704d124e689a2495a13449346268926404d124fc89a2499e1344933e268924904d124ea89a249d213449356268925a04d124a089a249861344938e268925b04d1249e89a249aa134492e6268925804d124f489a249ee1344925e268925504d124d289a249a2134493f6268924604d124a889a249
private def mark3 : Nat :=
  0x9254383704a87064c950e09112a1c115254383084a8704fc950e0e712a1c141254382a04a87066c950e0f512a1c11d254382184a8707dc950e0c312a1c119254382d04a87068c950e0f912a1c145254383a84a87063c950e0cf12a1c191254382804a8704ac950e0bd12a1c1cd254383384a87061c950e08b12a1c169254382b04a8704cc950e0a112a1c135254383c84a87067c950e09712a1c1a1254382e04a8706ec950e0a512a1c13d254382584a87055c950e0d312a1c1f9254382104a87060c950e08912a1c165254383684a8706bc950e0ff12a1c1f1254382c04a87062c950e0ed12a1c1ed254382784a87049c950e0db12a1c1c9254383f04a87074c950e0f112a1c1d5254382884a8705fc950e08712a1c101254383204a87076c950e09512a1c15d254383984a8706dc950e0a312a1c1d9254382504a87078c950e09912a1c185254382284a87073c950e0af12a1c1d1254383004a8705ac950e0dd12a1c18d254382b84a87071c950e0eb12a1c1a9254382304a8705cc950e0c112a1c1f5254382484a87077c950e0f712a1c1e1254383604a8707ec950e0c512a1c17d254383d84a87045c950e0b312a1c139254382904a87070c950e0e912a1c1a5254382e84a8707bc950e09f12a1c1b1254383404a87072c950e08d12a1c1ad254383f84a87059c950e0bb12a1c13dfb4492b1f689266fed124b77da24999fb449379f689253fed1249d7da249e5fb449381f689248fed124ab7da249e1fb4492c9f68927dfed124817da249edfb449291f68925afed1249f7da24929fb449319f689277fed124c57da24975fb4493a1f689244fed124e37da24951fb449229f689249fed124d97da2499dfb4492f1f68925efed124877da249b9fb449339f68925bfed1248d7da24985fb4493c1f689270fed124bb7da24901fb449289f689255fed124b17da249cdfb4493d1f689242fed124ef7da24909fb449359f68925ffed124957da24915fb4492e1f68925cfed124b37da24931fb449269f689241fed124e97da249fdfb449231f689276fed124d77da249d9fb4492f9f689243fed124fd7da249a5fb449301f689278fed1248b7da24921fb449249f68926dfed124a17da249adfb449211f68924afed124bf7da24969fb449399f689247fed124a57da249b5fb449321f689274fed124837da24991fb4493a9f689279fed124f97da2495dfb449271f68924efed124e77da249f9fb4492b9f68924bfed124ed7da249c5fb449341f689240fed1249b7da249c1fb449209f689245fed124917da2498dfb449351f689252fed124cf7da24949fb4493d9f68926ffed124f57da249d5fb449261f68926cfed124d37da249f1fb4493e9f689271fed124c97da249

private theorem replay : Packed.walk 31 256 (lanes false) 512=lanes true := by
  apply Packed.four (a:=mark1) (b:=mark2) (c:=mark3) <;> decide +kernel

theorem leading (back : Bool) (s : Tape) :
    Same 23 (load back s) (header back).testBit := fun _ l => if_pos l

theorem extract (back : Bool) (s : Tape) : drop (load back s) 23=s :=
  Rec.tail _ _ _

private theorem laneSpec (output back : Bool) (v : State) :
    let s := unpack (lanes output) back v
    Same 23 s (header back).testBit ∧
    read (drop s 23)=(if output then next back v else v) ∧
    s 30=(output && toggle back v) := by
  rcases v with ⟨a,⟨b,c⟩,⟨d,e⟩,f,g⟩
  obtain ⟨h,u⟩ := check output back a b c d e f g
  refine ⟨fun j l => ?_,u⟩
  have q := congrArg (fun z : Nat => z.testBit j) h
  dsimp only at q
  rw [Nat.testBit_mod_two_pow,decide_eq_true l,Bool.true_and,Nat.testBit_shiftRight] at q
  exact q

private theorem same (s t : Tape) :
    Same 30 s t ↔ Same 23 s t ∧ read (drop s 23)=read (drop t 23) := by
  constructor
  · intro h
    refine ⟨fun j l => h j (by omega),?_⟩
    simp only [read,drop,h _ (show 23+0<30 by decide),h _ (show 23+1<30 by decide),
      h _ (show 23+2<30 by decide),h _ (show 23+3<30 by decide),
      h _ (show 23+4<30 by decide),h _ (show 23+5<30 by decide),
      h _ (show 23+6<30 by decide)]
  rintro ⟨l,e⟩ j u
  by_cases b : j<23
  · exact l _ b
  simp only [read,drop,State.mk.injEq,Prod.mk.injEq] at e
  rcases e with ⟨e₀,⟨e₂,e₃⟩,⟨e₁,e₄⟩,e₅,e₆⟩
  rcases (by omega : j=23 ∨ j=24 ∨ j=25 ∨ j=26 ∨ j=27 ∨ j=28 ∨ j=29) with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact e₀
  · exact e₁
  · exact e₂
  · exact e₃
  · exact e₄
  · exact e₅
  · exact e₆

private theorem difference {s t : Tape} (h : Same 30 s t) :
    (age 512 s 30 ^^ s 30)=(age 512 t 30 ^^ t 30) := by
  have e : age 512 s 30=age 512 t 30 ↔ s 30=t 30 := by
    constructor
    · intro q
      have z : Same 31 (age 512 s) (age 512 t) := by
        intro j l
        by_cases p : j=30
        · subst j;exact q
        exact h.later 512 j (by omega)
      exact earlier z 30 (by decide)
    intro q
    have z : Same 31 s t := by
      intro j l
      by_cases p : j=30
      · subst j;exact q
      exact h _ (by omega)
    exact z.later 512 30 (by decide)
  exact (show ∀ a b c d : Bool, (a=c ↔ b=d) → (a ^^ b)=(c ^^ d)
    by decide) _ _ _ _ e

/-- The header returns and the operation uses the actual seven cells.
    The first higher bit receives a toggle independent of its old value.
    All higher inputs are free. -/
theorem execute {s : Tape} {back : Bool} (h : Same 23 s (header back).testBit) :
    Same 23 (age 512 s) (header back).testBit ∧
    read (drop (age 512 s) 23)=next back (read (drop s 23)) ∧
    age 512 s 30=(s 30 ^^ toggle back (read (drop s 23))) := by
  let v := read (drop s 23)
  obtain ⟨before,ini,a⟩ := laneSpec false back v
  obtain ⟨after,out,b⟩ := laneSpec true back v
  have e : Same 30 (unpack (lanes false) back v) s :=
    (same _ _).mpr ⟨before.trans h.symm,ini⟩
  have q := Packed.transfer (by decide : 2≤31) (fit back v) 512 (lanes false)
  rw [replay] at q
  obtain ⟨r,g⟩ := (same _ _).mp (q.cut.trans (e.later _))
  refine ⟨r.symm.trans after,g.symm.trans out,?_⟩
  have z := difference e
  have w : unpack (lanes true) back v 30=age 512 (unpack (lanes false) back v) 30 :=
    q 30 (by decide)
  rw [←w,b,a,Bool.true_and,Bool.false_and,Bool.xor_false] at z
  exact (show ∀ a b c : Bool, c=(a ^^ b) → a=(b ^^ c) by decide) _ _ _ z

end Field.Pair.Prime.Epoch.Half.Memory.Switch
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
