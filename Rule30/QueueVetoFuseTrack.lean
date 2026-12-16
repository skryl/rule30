import Rule30.QueueVetoFuseLineRelay

/-! A raw high beside eleven eastern zeros is an active departure.
A low on the same single cell gives a stationary, permanent lock.
The background phase refers to the cell holding the raw voltage. -/
namespace Rule30.QueueVeto.FuseTrack
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue.Flare.Mill (slide slideRun)
open Packet (Has evolve)
open Center.Reverse (word)
set_option maxRecDepth 8192
set_option Elab.async false

def Face (x : Row) (s : Int) :=
  Base x s 124 ∧ ∀ i,s<i → i≤s+11 → x i=false

variable {x : Row} {s : Int}

private theorem highWord (h : Face x s) (b : x s=true) :
    Has x (s-34) 46 0x7969083e8 := by
  have z : ∀ j : Fin 46,(0x7969083e8:Nat).testBit j.val=
      if j.val<34 then bit (90+↑j.val) else decide (j.val=34) := by decide +kernel
  intro i l
  rw [z ⟨i,l⟩]
  dsimp only
  split
  · rw [h.1 _ (by omega),show 124+(s-34+↑i-s)=90+↑i by omega]
  by_cases g : i=34
  · rw [decide_eq_true g,show s-34+↑i=s by omega,b]
  rw [decide_eq_false g,h.2 _ (by omega) (by omega)]

theorem high (h : Face x s) (b : x s=true) :
    FuseLine.live (run x 17) (s-6) := by
  have z := (highWord h b).after 17 (m:=12) (by decide)
  rw [show s-34+↑(17:Nat)=s-17 by omega] at z
  have c : ∀ j : Fin 11,(evolve 0x7969083e8 17).testBit j.val=bit (55+↑j.val) := by
    decide +kernel
  constructor
  · intro i l
    by_cases e : i<s-17
    · rw [(Cut.baseRun h.1 17) _ (by omega)]
      exact same (by omega)
    obtain ⟨j,rfl⟩ : ∃ j : Nat,i=s-17+↑j := ⟨(i-(s-17)).toNat,by omega⟩
    rw [←z _ (by omega),c ⟨j,by omega⟩]
    congr 1;dsimp;omega
  have a := z 11 (by decide)
  rw [show s-17+↑(11:Nat)=s-6 by omega] at a
  exact a.symm.trans (by decide +kernel)

theorem lock (h : Face x s) (b : x s=false) :
    Cut.Locked (slide x (s-8)) 10 := by
  constructor
  · intro i l
    rw [slide,h.1 _ (by omega)]
    exact same (by omega)
  have z : Has (slide x (s-8)) 6 9 3 := by
    have c : ∀ j : Fin 9,(3:Nat).testBit j.val=
        if j.val<2 then bit (122+↑j.val) else false := by decide +kernel
    intro i l
    rw [c ⟨i,l⟩,slide]
    dsimp only
    split
    · rw [h.1 _ (by omega),show 124+(6+↑i+(s-8)-s)=122+↑i by omega]
    by_cases g : i=2
    · rw [show 6+↑i+(s-8)=s by omega,b]
    rw [h.2 _ (by omega) (by omega)]
  rw [Cut.chip z (r:=0) (by decide) (by decide)]
  decide +kernel

theorem shielded (h : Face x s) (b : x s=false) (t : Nat) (i : Int) (e : i<s-2) :
    run x t i=bit (124+39*↑t+(i-s)) := by
  have u := ((lock h b).keep (by decide) t).1 (i-(s-8)) (by omega)
  rw [slideRun,slide,Int.sub_add_cancel] at u
  exact u.trans (same (by omega))

end Rule30.QueueVeto.FuseTrack
