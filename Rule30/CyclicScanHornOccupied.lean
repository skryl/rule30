import Rule30.CyclicScanHornRead

/-! The complete generated words appear on ordinary cells. After p live words and q selected words the same two complete words are read at the head in FIFO order. At a fixed site the occupancy bit distinguishes a pending 0000 from emptiness. -/
namespace Rule30.CyclicScan.Horn
open HiddenTile.Holly
open HiddenTile.Holly.Home.Nine
set_option Elab.async false

variable {x : Row} {p q : Nat} {a b : Bool}

set_option maxHeartbeats 2000000 in
theorem fill : ∀i : Phase,Seven.sample i (Seven.tap 0 0 true)=decide (i≠4) := by
  decide +kernel

theorem Ready.occupied (g : Ready x p q a b) (j : Nat) :
    run x (tick j+1009) (-529)=true ↔ line p q a b j≠[] := by
  have h := (g.here j).ready
  rw [probe] at h
  have u := Seven.capture h 0 0 true
  rw [fill,Seven.raw,←run_add] at u
  change run x (tick j+1009) (-529)=decide (label p q a b j≠4) at u
  rw [u,decide_eq_true_eq,Ne,Ne,marked,ended]

theorem Ready.appended (g : Ready x p q a b) :
    dWord (visit x 1)=bits (D b) ∧ hWord (visit x 2)=bits (H a) := by
  obtain ⟨_,j,k,l,_⟩ := g.slots 1
  obtain ⟨_,r,s,t,_⟩ := g.slots 2
  obtain ⟨_,w,_,_,v⟩ := g.produced
  rw [dWord,hWord,j,k,l,r,s,t,w,v]
  cases a <;> cases b <;> decide

theorem Ready.returned (g : Ready x p q a b) :
    rawHead (visit x (Horn.first p q)) p q (Horn.first p q)=dWord (visit x 1) ∧
    rawHead (visit x (second p q)) p q (second p q)=hWord (visit x 2) := by
  rw [g.word,g.word,g.appended.1,g.appended.2,(fifo _ _ _ _).1,(fifo _ _ _ _).2]
  exact ⟨rfl,rfl⟩

theorem Ready.live (g : Ready x p q a b) (j : Nat) (l : j<p) :
    rawHead (visit x (2+j)) p q (2+j)=[false,false,true,false] ∧
    run x (tick (2+j)+1009) (-529)=true := by
  rw [g.word,held (by omega) (by omega),g.occupied]
  refine ⟨rfl,?_⟩
  rw [consumed (by omega),show p-j=p-j-1+1 by omega,List.replicate_succ]
  simp

end Rule30.CyclicScan.Horn
