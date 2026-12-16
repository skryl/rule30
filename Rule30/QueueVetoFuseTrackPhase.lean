import Rule30.QueueVetoFuseTrackBoundaryResult

/-! A phase-compatible eastern strip in place of the blank guard.
A low on the same single cell gives a stationary, permanent lock.
The background phase refers to the cell holding the raw voltage. -/
namespace Rule30.QueueVeto.FuseTrack.Phase
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue.Flare.Mill (slide slideRun)
open Packet (Has evolve)
open Center.Reverse (word)
set_option maxRecDepth 8192
set_option Elab.async false

def Face (x : Row) (s : Int) :=
  Base x s 124 ∧ ∀ i,s<i → i≤s+11 → x i=bit (85+(i-s))

variable {x : Row} {s : Int}

private theorem highWord (h : Face x s) (b : x s=true) :
    Has x (s-34) 46 0x3467969083e8 := by
  have z : ∀ j : Fin 46,(0x3467969083e8:Nat).testBit j.val=
      if j.val<34 then bit (90+↑j.val) else if j.val=34 then true else bit (51+↑j.val) := by decide +kernel
  intro i l
  rw [z ⟨i,l⟩]
  dsimp only
  split
  · rw [h.1 _ (by omega),show 124+(s-34+↑i-s)=90+↑i by omega]
  by_cases g : i=34
  · rw [if_pos g,show s-34+↑i=s by omega,b]
  rw [if_neg g,h.2 _ (by omega) (by omega),show 85+(s-34+↑i-s)=51+↑i by omega]

theorem high (h : Face x s) (b : x s=true) :
    FuseLine.live (run x 17) (s-6) := by
  have z := (highWord h b).after 17 (m:=12) (by decide)
  rw [show s-34+↑(17:Nat)=s-17 by omega] at z
  have c : ∀ j : Fin 11,(evolve 0x3467969083e8 17).testBit j.val=bit (55+↑j.val) := by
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
  have z : Has (slide x (s-8)) 6 9 0x63 := by
    have c : ∀ j : Fin 9,(0x63:Nat).testBit j.val=
        if j.val<2 then bit (122+↑j.val) else if j.val=2 then false else bit (83+↑j.val) := by decide +kernel
    intro i l
    rw [c ⟨i,l⟩,slide]
    dsimp only
    split
    · rw [h.1 _ (by omega),show 124+(6+↑i+(s-8)-s)=122+↑i by omega]
    by_cases g : i=2
    · rw [if_pos g,show 6+↑i+(s-8)=s by omega,b]
    rw [if_neg g,h.2 _ (by omega) (by omega),show 85+(6+↑i+(s-8)-s)=83+↑i by omega]
  rw [Cut.chip z (r:=0) (by decide) (by decide)]
  decide +kernel

theorem shielded (h : Face x s) (b : x s=false) (t : Nat) (i : Int) (e : i<s-2) :
    run x t i=bit (124+39*↑t+(i-s)) := by
  have u := ((lock h b).keep (by decide) t).1 (i-(s-8)) (by omega)
  rw [slideRun,slide,Int.sub_add_cancel] at u
  exact u.trans (same (by omega))

end Rule30.QueueVeto.FuseTrack.Phase
