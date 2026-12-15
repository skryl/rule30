import Rule30.CompassGrowthCounterRaceMarchResult

/-!
The recurrent shield determines a period-eleven trace on both
sites 7 and 8 after the initial five ticks. In particular an
arbitrary upper continuation cannot disrupt this clock.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Stride
open Beacon (Armed)
open Queue.Flare (bit shield)
open Center.Reverse (word short)

def low (p : Nat) := decide (p=1 ∨ p=2 ∨ p=7 ∨ p=8 ∨ p=10)
def middle (p : Nat) := decide (p≠0 ∧ p≠2 ∧ p≠8)
def high (p : Nat) := decide (p=0 ∨ p=1 ∨ p=9)

structure Stable (z : Row) (p : Nat) : Prop where
  first : z 6=low p
  second : z 7=middle p
  third : z 8=high p

private theorem closed (p : Fin 11) (d : Bool)
    (a : p.val=10 → d=false)
    (b : 3≤(p.val+1)%11 →
      localRule (middle p.val) (high p.val) d=high ((p.val+1)%11)) :
    localRule (bit (17+39*(p.val:Int))) (low p.val) (middle p.val)=low ((p.val+1)%11) ∧
    localRule (low p.val) (middle p.val) (high p.val)=middle ((p.val+1)%11) ∧
    localRule (middle p.val) (high p.val) d=high ((p.val+1)%11) := by
  decide +revert +kernel

private theorem forced (p : Nat) (h : 3≤p) (l : p<11) :
    ∀i : Fin 512,(shield p).testBit i.val=true → i.val.testBit 2=high p := by
  have : p=3 ∨ p=4 ∨ p=5 ∨ p=6 ∨ p=7 ∨ p=8 ∨ p=9 ∨ p=10 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

variable {z : Row} {t : Nat}

private theorem third (a : Armed z 0) (b : 3≤t%11) : run z t 8=high (t%11) := by
  have g := forced (t%11) b (by omega) ⟨word _ _ 9,short ..⟩ (a.live.protected a.held t).2
  dsimp only at g
  rw [Center.word_bit _ _ (by decide)] at g
  exact g

private theorem fourth (a : Armed z 0) (b : t%11=10) : run z t 9=false :=
  (a.recurs b).two

theorem stable (a : Armed z 0) (l : 5≤t) : Stable (run z t) (t%11) := by
  induction l with
  | refl =>
    have g := (a.live.protected a.held 5).2
    have v := (by decide +kernel : ∀i : Fin 512,(shield 5).testBit i.val=true →
        i.val.testBit 0=false ∧ i.val.testBit 1=true)
      ⟨word _ _ 9,short ..⟩ g
    dsimp only at v
    rw [Center.word_bit _ _ (by decide),Center.word_bit _ _ (by decide)] at v
    exact ⟨v.1,v.2,third a (by decide)⟩
  | @step t _ ih =>
    have e : run z t 5=bit (17+39*↑(t%11:Nat)) := by
      rw [(a.live.protected a.held t).1 _ (by decide)]
      apply Queue.Flare.same
      unfold Queue.Flare.gate
      omega
    have u : localRule (middle (t%11)) (high (t%11)) (run z t 9)=run z (t+1) 8 := by
      rw [←ih.second,←ih.third];rfl
    have v := closed ⟨t%11,by omega⟩ (run z t 9) (fourth a)
      (fun h => by dsimp only at *;rw [u,show (t%11+1)%11=(t+1)%11 by omega];exact third a (by omega))
    dsimp only at v
    rw [show (t%11+1)%11=(t+1)%11 by omega] at v
    refine ⟨?_,?_,?_⟩
    · rw [←v.1,←e,←ih.first,←ih.second];rfl
    · rw [←v.2.1,←ih.first,←ih.second,←ih.third];rfl
    rw [←v.2.2,u]

theorem repeats (a : Armed z 0) (l : 5≤t) :
    run z (t+11) 7=run z t 7 ∧ run z (t+11) 8=run z t 8 := by
  have p := stable a l
  have q := stable (t:=t+11) a (by omega)
  rw [show (t+11)%11=t%11 by omega] at q
  exact ⟨q.second.trans p.second.symm,q.third.trans p.third.symm⟩

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Stride
