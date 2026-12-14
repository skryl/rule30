import Rule30.SwitchNeutral

/-!
Every 24-site window in the stock determines the first bit of its
preimage, regardless of the two unknown end bits. Iterating this local
fact gives one fixed pair of backgrounds for all finite programs.
-/
namespace Rule30.Switch
open Diagonal.Packets
open Ground (right EqualTo)
open Packet Plan.Packed

def decode (a b : Bool) : Nat → Nat → Bool × Bool
  | 0,_ => (a,b)
  | n+1,v =>
    let p := decode a b n (v >>> 1)
    (v.testBit 0 ^^ (p.1 || p.2),p.1)

private theorem decoded {r : Row} {i : Int} {n v : Nat}
    (h : Has (right r 1) i n v) :
    decode (r (i+n)) (r (i+n+1)) n v=(r i,r (i+1)) := by
  induction n generalizing i v with
  | zero => simp [decode]
  | succ n ih =>
    have k : Has (right r 1) (i+1) n (v >>> 1) := by
      intro j hj
      rw [Nat.testBit_shiftRight,h _ (by omega)]
      congr 1;omega
    have a := h 0 (by omega)
    rw [Int.natCast_zero,Int.add_zero,Ground.step] at a
    simp only [right,run,Int.natCast_zero,Int.add_zero] at a
    rw [decode,show i+↑(n+1:Nat)=i+1+n by omega,ih k,a,
        show i+1+1=i+2 by omega]
    simp [localRule]

private def window (j : Nat) := join 1 76 tile tile >>> j

set_option maxHeartbeats 2000000 in
private theorem sync : ∀ j : Fin 76, ∀ a b : Bool,
    (decode a b 24 (window j.val)).1=tile.testBit ((j.val+27)%76) := by
  decide +kernel

theorem back {r : Row} {n : Int} {t : Nat}
    (h : EqualTo (right r 1) (right stock (t+1)) n) :
    EqualTo r (right stock t) (n-23) := by
  intro i hi
  let j := ((i+49*↑(t+1:Nat)+155)%76).toNat
  have k : Has (right r 1) i 24 (window j) := by
    intro l hl
    rw [window,Nat.testBit_shiftRight,packed_pair _ (by unfold j;omega),
        h _ (by omega),rotated]
    exact shifted (by unfold j;omega)
  have u := congrArg Prod.fst (decoded k)
  rw [sync ⟨j,by unfold j;omega⟩] at u
  rw [rotated,stock,show ((i+49*t+155)%76).toNat=(j+27)%76 by unfold j;omega]
  exact u.symm

theorem past {r : Row} {n : Int} {t : Nat}
    (h : EqualTo (right r t) (right stock t) n) : EqualTo r stock (n-23*t) := by
  induction t generalizing n with
  | zero =>
    intro i hi
    simpa [right,run] using h i (by omega)
  | succ t ih =>
    rw [Ground.add] at h
    rw [show n-23*↑(t+1:Nat)=n-23-23*t by omega]
    exact ih (back h)

theorem fixed {p : Program} {n : Nat} (h : Ends p n) (x : Bool) :
    EqualTo (row p x) stock (-80-392*n) := by
  have a := past (join_stock h x)
  rwa [show -80-24*(n:Int)-23*↑(16*n:Nat)= -80-392*n by omega] at a

theorem support (xs : List Card) (x : Bool) :
    (∀ i>0, row (pad xs) x i=false) ∧
    EqualTo (row (pad xs) x) stock (-80-392*xs.length) :=
  ⟨blank _ _,fixed (padded xs) x⟩

end Rule30.Switch
