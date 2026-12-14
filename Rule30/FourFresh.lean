import Rule30.FourControl

/-!
Immediately before the active subtraction the higher digit is
written again on its own ray. At this instant changing the number's
input digit has changed just this one site of the whole row.
-/
namespace Rule30.Four
open Packet Plan.Packed Stride
open Diamond (Digits borrow)
open Forward (put)
open Forward.Cert (edit edited)
open Diagonal.Packets.Ground (right)

namespace Cert
def wide (a b c : Bool) := join 1 500 (code a) (word b c)
def snap (a b c : Bool) := evolve (wide a b c) 237

set_option maxRecDepth 24000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 1024

theorem previous (b c : Bool) :
    checkSteps (evolve (word b c) 236) 120 504 (word b c)
      (List.replicate 78 true ++ [false,false])=true ∧
    (evolve (word b c) 236).testBit 119=(!b) := by decide +revert +kernel

theorem isolated (a b c : Bool) :
    checkSteps (snap a b c) 620 1004 (wide a b c) (List.replicate 79 true)=true ∧
    (snap a b c).testBit 619=b := by decide +revert +kernel

theorem change (a b c x : Bool) :
    agree 620 (edit (snap a b c) 619 x) (snap a x c)=true := by
  decide +revert +kernel
end Cert

def mark (u v : Bool) (k : Nat) := time u v k+237
def cell (u v : Bool) (k : Nat) := addr k+↑(mark u v k)

theorem marked (u v : Bool) (k : Nat) :
    mark u v k=clock k+552+12*low u v := by
  unfold mark time
  rw [delay]
  omega

theorem frame (u v : Bool) (p : Digits) (k : Nat) :
    Has (run (seed u v p) (mark u v k)) (cell u v k-619) 620
      (Cert.snap (p (1+k)) (p k) (borrow p true k)) := by
  have h := orbit u v p k
  have a : Has (run (seed u v p) (time u v k)) (index u v k-1000) 500
      (code (p (1+k))) := h.tape 1
  have z := a.append (m:=504) (b:=Cert.word (p k) (borrow p true k))
    (by rw [show index u v k-1000+↑(500:Nat)=index u v k-500 by omega]
        simpa only [Nat.zero_add] using window h)
  have e := sound z (Cert.isolated _ _ _).1
  rw [show elapsed (List.replicate 79 true)=237 by decide +kernel,← run_add,
    show index u v k-1000+↑(237:Nat)=cell u v k-619 by
      unfold index cell mark addr;omega] at e
  exact e

theorem refreshed (u v : Bool) (p : Digits) (k : Nat) :
    right (seed u v p) (time u v k+236) (addr k)=(!(p k)) ∧
    right (seed u v p) (mark u v k) (addr k)=p k := by
  have w := window (orbit u v p k)
  simp only [Nat.zero_add] at w
  have a := sound w (Cert.previous _ _).1 119 (by decide)
  rw [show elapsed (List.replicate 78 true ++ [false,false])=236 by decide +kernel,
    ← run_add,show index u v k-500+↑(236:Nat)+↑(119:Nat)=addr k+↑(time u v k+236:Nat)
    by unfold index addr;omega] at a
  have b := frame u v p k 619 (by decide)
  rw [show cell u v k-619+↑(619:Nat)=cell u v k by omega] at b
  exact ⟨a.symm.trans (Cert.previous _ _).2,b.symm.trans (Cert.isolated _ _ _).2⟩

private theorem retained (u v : Bool) (p : Digits) (k l i : Nat) (hi : i<500) :
    run (seed u v p) (time u v k) (index u v k-500*(↑l+1)+i)=
      (code (p (l+k))).testBit i := ((orbit u v p k).tape l i hi).symm

theorem replace (u v : Bool) (p : Digits) (k : Nat) (x : Bool) :
    run (seed u v (Twice.alter p k x)) (mark u v k)=
      put (run (seed u v p) (mark u v k)) (cell u v k) x := by
  have a := frame u v (Twice.alter p k x) k
  rw [Twice.borrow_at,show Twice.alter p k x (1+k)=p (1+k) by simp [Twice.alter],
      show Twice.alter p k x k=x by simp [Twice.alter]] at a
  have b := (edited (frame u v p k) 619 x).replace (Nat.le_refl _) (Cert.change _ _ _ x)
  rw [show cell u v k-619+↑(619:Nat)=cell u v k by omega] at b
  funext j
  by_cases inside : cell u v k-619≤j ∧ j≤cell u v k
  · let i := (j-(cell u v k-619)).toNat
    have e := (a i (by unfold i;omega)).symm.trans (b i (by unfold i;omega))
    rwa [show cell u v k-619+↑i=j by unfold i;omega] at e
  rw [put,if_neg (by omega)]
  by_cases upper : cell u v k<j
  · apply light_cone
    intro i lo _
    rw [load_high,put,if_neg (by unfold cell at upper;omega)]
  rw [mark,run_add,run_add]
  apply light_cone
  intro i _ hi
  have bound : i<index u v k-500 := by
    unfold cell mark addr at inside upper
    unfold index;omega
  obtain ⟨l,q,lt,e⟩ := locate (i-index u v k-452) (by omega)
  have nonzero : l+k≠k := by unfold edge at e;omega
  rw [show i=index u v k-500*(↑l+1)+q by unfold edge at e;omega,
    retained _ _ _ _ _ _ lt,retained _ _ _ _ _ _ lt,Twice.alter,if_neg nonzero]

end Rule30.Four
