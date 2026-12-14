import Rule30.WatchHeadMuxReplay
import Rule30.CheckedStrip

/-!
The first two transactions on 11 01 repeat after 262144 ticks,
much sooner than the general power-of-two bound. The kernel checks
64 blocks of 4096 forward ticks in parallel, including every join.
-/
namespace Rule30.HeadMux
open Packet PhaseReader PhaseReader.Memory.Route Strip Routing

def exampleCards : List Card := [.pair true true, .pair false true]
def exampleRow := seed false exampleCards
def exampleWord : Nat := 0xca21f9bca45f
private def literal : Row := fun i => exampleWord.testBit (i+48).toNat

private theorem high (i : Int) (hi : -24 ≤ i) : exampleRow i = literal i := by
  by_cases e : i<0
  · have u : Has exampleRow (-24) 24 0xca21f9 :=
      (supply (start false exampleCards).rest).1
    have z : ∀ j : Fin 24, (0xca21f9:Nat).testBit j.val =
        exampleWord.testBit (j.val+24) := by decide +kernel
    have h := u (i+24).toNat (by omega)
    rw [z ⟨_,by omega⟩,show -24+↑(i+24).toNat=i by omega] at h
    rw [literal,show (i+48).toNat=(i+24).toNat+24 by omega]
    exact h.symm
  have small : exampleWord < 2^(i+48).toNat :=
    Nat.lt_of_lt_of_le (show exampleWord < 2^48 by decide)
      (Nat.pow_le_pow_right (by decide) (by omega))
  simp [literal,Nat.testBit_lt_two_pow small,exampleRow,seed,e]

private theorem second (j : Int) (lo : -48≤j) (hi : j < -24) :
    front exampleRow 16 j = front literal 16 j := by
  have y : Has (board exampleRow 1) (-24) 24 0xe4913b :=
    (supply ((start false exampleCards).run 1).rest).1
  have d : Has literal (-48) 56 exampleWord := by
    intro i _
    rw [literal,show (-48+(i:Int)+48).toNat=i by omega]
  have u := (d.after (m:=24) 16 (by decide)).replace (m:=24)
    (b:=0xe4913b) (by decide) (by decide +kernel)
  have e := (y (j+48).toNat (by omega)).symm.trans (u _ (by omega))
  rw [board,atSite,show -24*↑(1:Nat)+(-24+↑(j+48).toNat)=j by omega,
    show -48+↑(16:Nat)+↑(j+48).toNat=j+16 by omega] at e
  exact e

theorem example_bits (i : Nat) :
    exampleRow (-48+i) = exampleWord.testBit i := by
  have back (n : Nat) : ∀ j : Int, -48 ≤ j → -24-n ≤ j → exampleRow j = literal j := by
    induction n with
    | zero => intro j _ hj;exact high j (by omega)
    | succ n ih =>
      intro j lo hi
      by_cases a : -24 ≤ j
      · exact high j a
      have h := Op.edge exampleRow literal 16 (j+16)
        (fun k hk => ih k (by omega) (by omega))
      have u := second j lo (by omega)
      change run exampleRow 16 (j+16) = run literal 16 (j+16) at u
      rw [show j+16-↑(16:Nat)=j by omega,u,Bool.xor_self] at h
      exact (show ∀ a b : Bool, (a ^^ b) = false → a = b by decide) _ _ h.symm
  rw [back 24 _ (by omega) (by omega),literal,show (-48+(i:Int)+48).toNat=i by omega]

open Plan.Packed (bit)
private def lanes : Nat := 0xffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffff0000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff0000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffaaaaaaaaaaaaaaaa666666666666666677777777777777776666666666666666ffffffffffffffff88888888888888884444444444444444c3c3c3c3c3c3c3c34040404040404040d0d0d0d0d0d0d0d077887788778877886ac695396ac695395dad92625dad9262f5dde39bf5dde39bafa3e377afa3e3773296e9e73296e9e7ba7a17b64585e849fbd8fd4ffcbebb83
private def masks : Nat := (2^(64*48)-1)/(2^64-1)
private def rotated : Nat :=
  ((lanes ^^^ (lanes &&& masks)) >>> 1) ||| ((lanes &&& masks) <<< 63)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 30000 in
private theorem orbitChecked : CheckedStrip.evolve 64 lanes 4096 = rotated := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 30000 in
private theorem table : ∀ i : Fin 48, ∀ j : Fin 64,
    bit 64 rotated i.val j.val = bit 64 lanes i.val ((j.val+1)%64) := by decide +kernel

set_option exponentiation.threshold 3200 in
private theorem absent (x i j : Nat) (sm : x < 2^(64*48)) (hi : 48≤i) :
    bit 64 x i j = false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le sm (Nat.pow_le_pow_right (by decide) (by omega)))

private theorem advance (i j : Nat) (lt : j < 64) :
    bit 64 rotated i j = bit 64 lanes i ((j+1)%64) := by
  by_cases h : i<48
  · exact table ⟨i,h⟩ ⟨j,lt⟩
  rw [absent _ _ _ (by decide +kernel) (by omega),
      absent _ _ _ (by decide +kernel) (by omega)]

private theorem blocks (k : Nat) :
    ∀ i : Nat, bit 64 lanes i (k%64) = atSite (front exampleRow (k*4096)) (-48) i := by
  induction k with
  | zero =>
    intro i
    have same : atSite (front exampleRow (0*4096)) (-48) i = exampleWord.testBit i := by
      simpa [atSite,front,run] using example_bits i
    rw [same]
    by_cases h : i < 48
    · have u : ∀ j : Fin 48, bit 64 lanes j.val 0 = exampleWord.testBit j.val :=
        by decide +kernel
      exact u ⟨i,h⟩
    have sm : exampleWord < 2^i :=
      Nat.lt_of_lt_of_le (show exampleWord < 2^48 by decide)
        (Nat.pow_le_pow_right (by decide) (by omega))
    rw [absent _ _ _ (by decide +kernel) (by omega),Nat.testBit_lt_two_pow sm]
  | succ k ih =>
    intro i
    have u := CheckedStrip.trace ih 4096 i
    rw [orbitChecked,advance _ _ (Nat.mod_lt _ (by decide)),Nat.mod_add_mod] at u
    rw [Nat.succ_mul,combine,←Connect.local_eq]
    exact u

theorem example_return (j : Int) (lo : -48≤j) : front exampleRow 262144 j = exampleRow j := by
  have u := (blocks 64 (j+48).toNat).symm.trans (blocks 0 (j+48).toNat)
  change front exampleRow 262144 (-48+↑(j+48).toNat) = front exampleRow 0 (-48+↑(j+48).toNat) at u
  rw [show -48+↑(j+48).toNat=j by omega] at u
  exact u.trans (by simp only [front,run,Int.natCast_zero,Int.add_zero])

end Rule30.HeadMux
