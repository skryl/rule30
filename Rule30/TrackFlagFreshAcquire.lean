import Rule30.TrackFlagFreshWitness

/-! Ten successive received ones put every waiting state on a
genuine packet boundary. At the next first packet the comparison
state is identical to that of the uninterrupted receiver. -/
namespace Rule30.TrackPairRead.Fresh
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Queue (body)
open TrackFlag.Slate
open TrackFlag.Glide (P)
open TrackFlag.Walk.Feed (date)
set_option Elab.async false
set_option maxHeartbeats 2200000

variable {p : CTS.Program} {A : Type} {a r e i : Nat} {w : Word}

def rank : Gate A → Nat
  | .wait y => y.val
  | .active _ => 10

theorem rises (c : Engine p A) {s : Gate A} (g : i≤rank s) (l : i<10) :
    i+1≤rank (update c s true).1 := by
  cases s with
  | active x => exact l
  | wait k =>
    change i≤k.val at g
    simp only [update]
    split
    · exact Nat.succ_le_succ g
    exact l

theorem trained (c : Engine p A) (g : ∀j,j<10 → heard p w r (e+j) ∧ signal (e+j)=true) :
    awake (data c w r (e+10)) := by
  have y (k : Nat) (l : k≤10) : k≤rank (data c w r (e+k)) := by
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      obtain ⟨b,t⟩ := g k l
      rw [←Nat.add_assoc,data,receive,if_pos b,t]
      exact rises c (ih (by omega)) l
  have d := y 10 (Nat.le_refl _)
  cases h : data c w r (e+10) with
  | active s => exact ⟨_,rfl⟩
  | wait k =>
    rw [h] at d
    change 10≤k.val at d;omega

theorem timely (p : CTS.Program) (l : r≤e) : r+4≤date p e := by
  have y := TrackFlag.Walk.spacious p e
  have b := Solo.room p e
  omega

theorem inBlock (g : block (P p) a) (b : ask a=body w)
    (h : r≤a) (l : i<width a) : heard p w r (a+i) := by
  have y := stable g l
  exact ⟨⟨y.1,y.2.2.2.1.trans b⟩,timely p (by omega)⟩

theorem eventuallyAwake (c : Engine p A) (w : Word) (r : Nat) :
    ∃j,awake (data c w r j) := by
  obtain ⟨a,l,g,b,d,h⟩ := offered (P p) w r
  let n := side a
  have u := large d
  refine ⟨a+(16*n+6)+10,trained c ?_⟩
  intro i t
  rw [Nat.add_assoc a,Nat.add_assoc (16*n)]
  refine ⟨inBlock g b (by omega) (by unfold width span n;omega),?_⟩
  have y := (position p g b (k:=side a) (by omega) (j:=6+i) (by omega)).2.2
  rw [y,h]
  exact ten i t

theorem first (n x : Nat) : packet n x 0/1024%2=1 := by
  have y := (keys n 0).2.2.1.mpr rfl
  have a : header n x 0<8 := Nat.mod_lt _ (by decide)
  have b : upper n x 0<8 := Nat.mod_lt _ (by decide)
  have c : lower n x 0<8 := Nat.mod_lt _ (by decide)
  unfold packet
  omega

theorem newBlock (p : CTS.Program) (g : block (P p) a) (b : ask a=body w) :
    reset (memory p (P p) w (a+15)) (signal (a+15)) := by
  have l := positive a
  have d := Nat.mul_pos l l
  obtain ⟨i,y,k⟩ := position p g b (k:=0) d (j:=15) (by decide)
  simp only [Nat.mul_zero,Nat.zero_add] at i y k
  rw [reset,i,y,k,pulled _ _ (by decide)]
  simpa using first (side a) (ticket a)

theorem eventuallyLocked (c : Engine p A) (w : Word) (r : Nat) :
    ∃e,r+4≤date p e ∧ locked c (data c w r e) (memory p (P p) w e) := by
  obtain ⟨j,u⟩ := eventuallyAwake c w r
  obtain ⟨a,l,g,b,_,_⟩ := offered (P p) w (j+r)
  have h : heard p w r (a+15) := inBlock g b (by omega) (by
    have f := Nat.mul_pos (positive a) (positive a)
    unfold width span;omega)
  refine ⟨a+15+1,timely p (by omega),?_⟩
  rw [data,receive,if_pos h]
  exact (joined c h.1 (followsAll c w r _)).2.2 (awakeLater c u (by omega)) (newBlock p g b)

theorem eventuallyEqual (c : Engine p A) (w : Word) (r : Nat) :
    ∃e,∀j,e≤j → report c w r j=alarm p (P p) w j := by
  obtain ⟨e,d,h⟩ := eventuallyLocked c w r
  exact ⟨e,fun _ l => complete c d h l⟩

end Rule30.TrackPairRead.Fresh
