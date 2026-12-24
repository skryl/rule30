import Rule30.BobbinLogicTailPrimeEpochSwitchMemory

/-!
Two 64-command orbits of the first ten payload cells. The certificate
lists only the ten-bit projections at command boundaries. Its single
packed calculation checks every ordinary tick between them. The first
seven cells have the same initial state in both programs.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
namespace Field.Pair.Prime.Epoch.Half.Memory.Switch
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Program.Stream

set_option Elab.async false
set_option maxRecDepth 36000
set_option maxHeartbeats 18000000

private def atlas (down : Bool) : Nat :=
  if down then
    0x6f89d6606b61a05181f3d793dee0cbe9aa590393cfb1dc60eb81985b8073b7bbd4e34b89a2570313efa9de626be1805983f357b3d6e2cb698a5101934f91d462eb01b8538273379bdce14b09825f0113
  else
    0x2fb9da616b21b05d82f31783d2e1cba9ba5d00930fa1d863eb41a85f8173f78bd0e04b49925b0213af99d2636ba1905580f397a3dae3cb299a5502938f81d061ebc18857837377abd8e24bc9b2530013

def image (down : Bool) (i : Nat) := (atlas down >>> (10*(i%64)))%1024
def packet (w : Nat) := header false ||| (w <<< 23)

private def grid (a : Bool) :=
  Packed.words 33 (fun i => packet (image (i.testBit 6) (i+a.toNat))) 128

private def mark1 : Nat :=
  0x9302d124d6e168925060b44922a85a2495902d1249fe1689261e0b4492b685a2494b02d124a2e168925260b44927a85a249a102d124a3e168926fe0b4492e685a2497302d124e6e168927860b4493ea85a2497902d1248fe1689279e0b4493f685a2492b02d124d2e168924a60b4492ba85a2490102d12493e1689247e0b44922685a2491302d12496e168927060b44932a85a249d902d124dfe1689241e0b4493b685a249cb02d124e2e168927260b44937a85a2492102d124e3e168924fe0b4493e685a249f302d124a6e168925860b4492ea85a249f902d124cfe1689259e0b4492f685a249ab02d12492e168926a60b4493ba85a2498102d124d3e1689267e0b44932685a2495302d124f6e168926060b4493aa85a2491902d124bfe1689271e0b44933685a2490b02d124c2e168924260b4493fa85a249e102d124c3e168925fe0b44926685a2493302d12486e168926860b44936a85a249b902d124efe1689249e0b44937685a249eb02d124f2e168927a60b44923a85a249c102d124b3e1689257e0b4493a685a249d302d124b6e168924060b4492aa85a2499902d124ffe1689251e0b44923685a2498b02d12482e168926260b4492fa85a2496102d12483e168927fe0b44936685a249b302d124c6e168924860b44926a85a2493902d124afe1689269e0b44927685a2496b02d124b2e168925a60b44933a85a2494102d124f3e1689277e0b4492a685a249
private def mark2 : Nat :=
  0x5c4d124e3826892679134493c509a249ebc4d124aa8268925f1134493d909a2498dc4d124cf8268925d9134493f509a24943c4d124ee826892711134492a909a249a5c4d124d38268925f91344930509a2494bc4d124ba8268924711344921909a249adc4d124ff8268927591344933509a249e3c4d124de826892591134493e909a24985c4d124a3826892479134492c509a2496bc4d124ea8268927f1134492d909a2490dc4d1248f8268927d9134492f509a249c3c4d124ae826892511134493a909a24925c4d124938268927f91344920509a249cbc4d124fa8268926711344931909a2492dc4d124bf8268925591344923509a24963c4d1249e826892791134492e909a24945c4d124c38268927791344934509a249abc4d1248a8268924f11344925909a249cdc4d124af8268924d91344937509a24983c4d124ce8268924111344922909a24965c4d124b38268926f91344928509a2498bc4d124da8268927711344929909a2496dc4d124df826892459134492b509a249a3c4d124be8268924911344926909a249c5c4d124838268925791344924509a2492bc4d124ca8268926f11344935909a2494dc4d124ef8268926d91344927509a24903c4d1248e8268926111344932909a249e5c4d124f38268924f91344938509a2490bc4d1249a8268925711344939909a249edc4d1249f826892659134493b509a24923c4d124fe8268926911344936909a249
private def mark3 : Nat :=
  0xa63ed124977f689265afb449294fda2492c3ed124967f68926b2fb449330fda2495e3ed124db7f689267afb449244fda249843ed124ca7f68924d2fb449220fda249063ed124877f68925dafb4492d4fda2494c3ed124e67f6892732fb449370fda2493e3ed1248b7f68927fafb449284fda249a43ed124fa7f6892452fb449260fda249263ed124d77f689245afb449394fda249ac3ed124d67f68924b2fb449230fda249de3ed1249b7f689247afb449344fda249043ed1248a7f68926d2fb449320fda249863ed124c77f68927dafb4493d4fda249cc3ed124a67f6892532fb449270fda249be3ed124cb7f68925fafb449384fda249243ed124ba7f6892652fb449360fda249e63ed124b77f689255afb449314fda249ec3ed124b67f68925b2fb4492b0fda2499e3ed124fb7f689277afb4493c4fda249443ed124aa7f68925d2fb4492a0fda249c63ed124e77f68924dafb449254fda2490c3ed124867f6892632fb4493f0fda2497e3ed124eb7f68924fafb449204fda249e43ed124da7f6892752fb4493e0fda249663ed124f77f689275afb449214fda2496c3ed124f67f68927b2fb4493b0fda2491e3ed124bb7f689257afb4492c4fda249c43ed124ea7f68927d2fb4493a0fda249463ed124a77f68926dafb449354fda2498c3ed124c67f6892432fb4492f0fda249fe3ed124ab7f68926fafb449304fda249643ed1249a7f6892552fb4492e0fda249

private theorem verify : Packed.walk 33 128 (grid false) 512=grid true := by
  apply Packed.four (a:=mark1) (b:=mark2) (c:=mark3) <;> decide +kernel

private theorem lanes : ∀(a down : Bool) (i : Fin 64),
    (grid a >>> (33*(i.val+64*down.toNat))) % 2^33 =
      packet (image down (i.val+a.toNat)) := by
  decide +kernel

private theorem slice (a down : Bool) (i : Nat) :
    Same 33 (take 33 (i%64+64*down.toNat) (grid a))
      (packet (image down (i+a.toNat))).testBit := by
  have h := lanes a down ⟨i%64,by omega⟩
  dsimp only [image] at h
  rw [show (i%64+a.toNat)%64=(i+a.toNat)%64 by omega] at h
  intro j l
  have e := congrArg (fun z : Nat => z.testBit j) h
  dsimp only at e
  rw [Nat.testBit_mod_two_pow,decide_eq_true l,Bool.true_and,Nat.testBit_shiftRight] at e
  exact e

private theorem lap (down : Bool) (i : Nat) :
    Same 33 (age 512 (packet (image down i)).testBit)
      (packet (image down (i+1))).testBit := by
  have l : i%64+64*down.toNat<128 := by cases down <;> simp <;> omega
  have e := Packed.transfer (by decide : 2≤33) l 512 (grid false)
  rw [verify] at e
  have a : Same 33 (take 33 (i%64+64*down.toNat) (grid false))
      (packet (image down i)).testBit := slice false down i
  exact ((a.later _).symm.trans e.symm).trans (slice true down i)

variable {s : Tape} {w : Nat}

theorem assemble (h : Same 10 s w.testBit) :
    Same 33 (load false s) (packet w).testBit := by
  intro j l
  rw [load,Rec.concat,packet,Nat.testBit_or,Nat.testBit_shiftLeft]
  by_cases e : j<23
  · simp [e,show ¬j≥23 by omega]
  have a := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le
    (by decide : header false<2^23) (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt e)))
  rw [if_neg e,h _ (by omega),a,decide_eq_true (by omega : j≥23)]
  simp

private theorem restore {x : Tape} (h : Same 33 x (packet w).testBit) :
    Same 10 (drop x 23) w.testBit := by
  intro i l
  have f := assemble (s:=w.testBit) (w:=w) (fun _ _ => rfl)
  have r : load false w.testBit (23+i)=w.testBit i := congrFun (extract _ _) _
  exact (h.trans f.symm _ (show 23+i<33 by omega)).trans r

/-- The offset chooses the correct phase of the table for the literal
    values of the two higher data cells. It is used only in the proof. -/
def offset (s : Tape) :=
  (s 7).toNat + 2*(s 9 ^^ (s 7 && !s 8)).toNat

private theorem begins (h : read s=initial false) :
    Same 10 s (image (s 8) (16*offset s)).testBit := by
  have e : ∀f g y : Bool,
      let w := image g (16*(f.toNat+2*(y ^^ (f && !g)).toNat))
      read w.testBit=initial false ∧ w.testBit 7=f ∧ w.testBit 8=g ∧ w.testBit 9=y := by
    decide +kernel
  obtain ⟨a,b,c,d⟩ := e (s 7) (s 8) (s 9)
  have q : read s=read (image (s 8) (16*offset s)).testBit := h.trans a.symm
  simp only [read,State.mk.injEq,Prod.mk.injEq] at q
  obtain ⟨a₀,⟨a₂,a₃⟩,⟨a₁,a₄⟩,a₅,a₆⟩ := q
  intro j l
  rcases (by omega : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9) with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact a₀
  · exact a₁
  · exact a₂
  · exact a₃
  · exact a₄
  · exact a₅
  · exact a₆
  · exact b.symm
  · exact c.symm
  · exact d.symm

theorem path (h : read s=initial false) (i : Nat) :
    Same 10 (visit false s i) (image (s 8) (i+16*offset s)).testBit := by
  induction i with
  | zero => rw [start,Nat.zero_add];exact begins h
  | succ i ih =>
    have e := ((assemble ih).later 512).trans (lap _ _)
    rw [restart,←compose,show 512+512*i=512*(i+1) by omega] at e
    rw [launched,show i+1+16*offset s=i+16*offset s+1 by omega]
    exact restore e

theorem tenth (h : read s=initial false) : Digit false s 5 9 := by
  have g : ∀(d : Bool) (k : Fin 4),
      let a := image d (32+16*k.val)
      let b := image d (16*k.val)
      (∀i : Fin 9,a.testBit i.val=b.testBit i.val) ∧ a.testBit 9≠b.testBit 9 := by
    decide +kernel
  have l : offset s<4 := by
    unfold offset
    cases s 7 <;> cases s 8 <;> cases s 9 <;> decide
  obtain ⟨a,b⟩ := g (s 8) ⟨offset s,l⟩
  have q := path h 32
  have w := begins h
  refine ⟨fun j t => (q _ (by omega : j<10)).trans ((a ⟨j,t⟩).trans (w _ (by omega)).symm),?_⟩
  change visit false s 32 9≠s 9
  rw [q 9 (by decide),w 9 (by decide)]
  exact b

end Field.Pair.Prime.Epoch.Half.Memory.Switch
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
