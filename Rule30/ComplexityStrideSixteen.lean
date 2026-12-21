import Rule30.ComplexityStrideCheck

/-!
Two sixteen-phase registers. The smaller one has antipodal phases
differing at just one site. The larger one exposes every binary digit
simultaneously, in positive polarity.
-/
namespace Rule30.Complexity.Stride
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 10000000

def small : Bank := ⟨32,16,[
  0xb2866687,
  0x145c89dd,
  0xb24f085d,
  0x1402f9cd,
  0xb2866673,
  0x145c889c,
  0xb24f0887,
  0x1402f89d,
  0xb2866685,
  0x145c89dc,
  0xb24f085f,
  0x1402f9cc,
  0xb2866671,
  0x145c889d,
  0xb24f0885,
  0x1402f89c]⟩

theorem smallCycle : small.Cycle := by
  unfold Bank.Cycle
  decide +kernel

def plain : Bank := ⟨341,16,[
  0x3c72d2d1de9d98327ba23569bc5c6676d6f1f744e9b6aae333be9916194703653c9832e7d7d4e880006ba,
  0x16b5c78795cc5a36413b22ebc7b4f4897fbed47642c7fd57a44b8c212f225e6e88b0364791b1a2c9000ddb,
  0x3def57d62f14f2e8b0b426db53e26083038fa568e5501ab3041e9e706c20d9ec8966e8561757250201bdf,
  0x169ce6b1aa6d22c6c979ee1ffe89a0d9666ea30bcb8aa37546cb4c59edde5ba4d0829edcaf36bc0a64379c,
  0x3c739d5751f8255d0364ff400c875ba289ed279b1e952f6a5d1e14a4fdd8fb03b9644ff16cfdb9908ef67,
  0x16b5ce5ab694760ada6e82068191d6fb2484f816754c2867d0d95f21021daa366be28420d3d21fe238ae69,
  0x3def38f5fc256d97f1ed64dd3215be3401c273296a1e5c91bba2cc72675f52e9d9a5ce5b898741a2e979c,
  0x169cecea6c3e0bfa30d4fa83d8472f9ae837e1c443d758f017bb2515c096c686c5a70f38fe83d6b726c367,
  0x3c72d2d1de9d98327ba23569bc5c6676d6f1f744e9b6aae333b4092f983d5ddd4f1facea0d69bdfc1dee9,
  0x16b5c78795cc5a36413b22ebc7b4f4897fbed47642c7fd57a44be98066369addda2d4352d5bbc79c3b5cec,
  0x3def57d62f14f2e8b0b426db53e26083038fa568e5501ab30418c30c8afc77ddf27aee87afbb567ebef2d,
  0x169ce6b1aa6d22c6c979ee1ffe89a0d9666ea30bcb8aa37546cb29e790963571dcc136edd363bea90d8ec7,
  0x3c739d5751f8255d0364ff400c875ba289ed279b1e952f6a5d144596382aebd5f1b0fefd8eab8d43baad5,
  0x16b5ce5ab694760ada6e82068191d6fb2484f816754c2867d0d9244a2af656d9acd77a0e1aad5ebaebb57a,
  0x3def38f5fc256d97f1ed64dd3215be3401c273296a1e5c91bba004125668bfa753b735bf757acdb6dbeb3,
  0x169cecea6c3e0bfa30d4fa83d8472f9ae837e1c443d758f017bb40cb00a9c983168bfcef876b353ffff8d4]⟩

theorem plainCycle : plain.Cycle := by
  unfold Bank.Cycle
  decide +kernel


theorem apart (j : Nat) :
    small.word (j+8)=small.word j ^^^ (if j%2=0 then 2 else 1) := by
  have h := (by decide +kernel : ∀r : Fin 16,
    small.word (r.val+8)=small.word r.val ^^^ (if r.val%2=0 then 2 else 1))
      ⟨j%16,by omega⟩
  have a : (j%16)%2=j%2 := by omega
  change small.word (j%16+8)=small.word (j%16) ^^^ (if (j%16)%2=0 then 2 else 1) at h
  rw [a] at h
  unfold Bank.word at h ⊢
  change (small.words[(j%16+8)%16]?).getD _ = (small.words[j%16%16]?).getD _ ^^^ _ at h
  rw [Nat.mod_add_mod,Nat.mod_mod] at h
  exact h

def digit (v : Frame) :=
  (v 338).toNat + 2*(v 331).toNat + 4*(v 266).toNat + 8*(v 16).toNat

theorem decode (j : Nat) : digit (plain.bits j)=j%16 := by
  have h := (by decide +kernel : ∀r : Fin 16, digit (plain.bits r.val)=r.val)
    ⟨j%16,by omega⟩
  change digit (plain.bits (j%plain.period))=j%16 at h
  rw [Bank.phase] at h
  exact h

theorem turn16 (j t : Nat) :
    loaded (run (seed 32 (small.bits j)) (2*t)) (-(t:Int)) 32 (small.bits (j+t)) :=
  Bank.initial smallCycle (by decide) _ _

theorem counter {x : Row} {u : Int} {j : Nat}
    (a : loaded x u 341 (plain.bits j)) (t : Nat) :
    digit (fun i => run x (2*t) (u-t-i))=(j+t)%16 := by
  have h (i : Nat) := Bank.site (i:=i) plainCycle (by decide) a t
  rw [←decode (j+t)]
  unfold digit
  simp only [h (i:=338) (by decide),h (i:=331) (by decide),
    h (i:=266) (by decide),h (i:=16) (by decide)]

theorem finite (j t : Nat) :
    digit (fun i => run (seed 341 (plain.bits j)) (2*t) (0-t-i))=(j+t)%16 :=
  counter (start _ _) t

end Rule30.Complexity.Stride
