import Rule30.HiddenTileWire

/-!
A single ordinary row carries a report.  Neither the detector's
positions nor its seven-bit comparison depend on tick or distance.
-/
namespace Rule30.HiddenBeacon
open HiddenTile
open Ruler (frame)

def Word (x : Row) (j : Int) : Prop :=
  ∀ i : Nat, i < 7 → x (j+i)=(51:Nat).testBit i

def Alarm (x : Row) : Prop := ∃ i : Fin 5, Word x (2*i.val)

set_option maxHeartbeats 4000000 in
theorem absent : ∀ a b : Bool, ∀ t : Fin 17, ∀ j : Fin 26, ¬ ∀ i : Fin 7,
    window a b t.val (j.val+i.val) = (51:Nat).testBit i.val := by
  decide +kernel

theorem quiet (f : Int → Bool) (t : Nat) (j : Int) : ¬ Word (braid f t) j := by
  intro w
  apply absent (f (j/26)) (f (j/26+1))
    ⟨t%17,by omega⟩ ⟨(j%26).toNat,by omega⟩
  intro i
  rw [← w _ i.isLt]
  dsimp only [window,braid,lane]
  rw [clock_mod,clock_mod]
  split
  · rw [show (j+↑i.val)/26=j/26 by omega,
      show ((j+↑i.val)%26).toNat=(j%26).toNat+i.val by omega]
  · rw [show (j+↑i.val)/26=j/26+1 by omega,
      show ((j+↑i.val)%26).toNat=(j%26).toNat+i.val-26 by omega]

theorem unlit (f : Int → Bool) (t : Nat) : ¬ Alarm (run (braid f 0) t) := by
  rintro ⟨i,w⟩
  apply quiet f t (2*↑i.val-↑t)
  rw [←idle]
  intro k hk
  rw [frame,show 2*↑i.val-(t:Int)+↑k+↑t=2*↑i.val+↑k by omega]
  exact w k hk

def Shows (t a : Nat) :=
  ∀ i : Fin (stage t).count, a+7≤(stage t).width i.val ∧
    ((stage t).value i.val >>> a)%2^7=51

set_option maxHeartbeats 2000000 in
theorem signs : Shows 4 80 ∧ Shows 50 21 := by
  unfold Shows
  decide +kernel

theorem sign {x : Row} {j : Int} {t a : Nat} (h : Ready x j)
    (ht : t≤68) (e : Shows t a) :
    Word (run x t) (j-78+↑a+↑t) := by
  obtain ⟨i,hi,g⟩ := (h.strip t ht).2
  have ⟨l,u⟩ := e ⟨_,hi⟩
  change a+7≤(stage t).width i at l
  change ((stage t).value i >>> a)%2^7=51 at u
  intro k hk
  rw [←u,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,
    show j-78+↑a+↑t+↑k=j-78+↑(a+k)+↑t by omega,← frame]
  simp only [decide_eq_true hk, Bool.true_and]
  exact g _ (by omega)

theorem Word.back {x : Row} {j : Int} {n t : Nat}
    (h : Word (run (frame x n) t) j) : Word (run x (n+t)) (j+n) := by
  intro i hi
  have w : frame (frame x n) t (j-t+i)=(51:Nat).testBit i := by
    rw [frame,show j-↑t+↑i+↑t=j+↑i by omega]
    exact h _ hi
  rw [←Ruler.add,frame,show j-↑t+↑i+↑(n+t)=j+↑n+↑i by omega] at w
  exact w

theorem pass {x : Row} {j : Int} (h : Ready x j) (n : Nat) :
    Word (run x (68*n+4)) (j-10*↑n+6) ∧
    Word (run x (68*n+50)) (j-10*↑n-7) := by
  have l := (sign (h.travel n) (by decide) signs.1).back
  have r := (sign (h.travel n) (by decide) signs.2).back
  constructor
  · rw [show j-10*↑n+6=j-78*↑n-78+↑(80:Nat)+↑(4:Nat)+↑(68*n) by omega]
    exact l
  · rw [show j-10*↑n-7=j-78*↑n-78+↑(21:Nat)+↑(50:Nat)+↑(68*n) by omega]
    exact r

theorem receive {x : Row} {j : Int} {t : Nat}
    (h : Ready (frame x t) j) (w : 7 ≤ j+↑t) :
    ∃ u : Nat, Alarm (run x (t+u)) ∧
      68*(j+↑t)-520 ≤ 10*(u:Int) ∧ 10*(u:Int) ≤ 68*(j+↑t)+448 := by
  by_cases e : (j+↑t)%2=0
  · let n := (j+↑t+6).toNat / 10
    let a := (j+↑t+6).toNat % 10 / 2
    have l := (pass h n).1.back
    have b : j-10*↑n+6+↑t=2*(a:Int) := by unfold a n; omega
    rw [b] at l
    exact ⟨68*n+4,⟨⟨a,by unfold a; omega⟩,l⟩,by unfold n; omega,by unfold n; omega⟩
  · let n := (j+↑t-7).toNat / 10
    let a := (j+↑t-7).toNat % 10 / 2
    have l := (pass h n).2.back
    have b : j-10*↑n-7+↑t=2*(a:Int) := by unfold a n; omega
    rw [b] at l
    exact ⟨68*n+50,⟨⟨a,by unfold a; omega⟩,l⟩,by unfold n; omega,by unfold n; omega⟩

end Rule30.HiddenBeacon
