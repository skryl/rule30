import Rule30.WatchHeadWind

/-!
Align the two inputs on opposite sides of site zero. The same local
signal can be monitored at fixed sites on every tick. At the first
hit the waiting controller has become the infinite selector program.
-/
namespace Rule30.HeadDispatch
open Ruler (frame add)

variable {x : Row} {j : Int}

theorem Header.station (h : Header x j) (m : Nat) (pos : 0<m)
    (g : Gap x j (8*m)) (d : Command x (j+16*↑m)) :
    let k := j+↑(8*m:Nat)
    Signal (run x (8*m)) k ∧ ∀ t<8*m, ¬Signal (run x t) k := by
  obtain ⟨a,b⟩ := (first h m pos g d).1
  dsimp only
  constructor
  · constructor
    · intro i hi
      rw [a _ hi,frame,show j-6+↑i+↑(8*m:Nat)=j+↑(8*m:Nat)-6+↑i by omega]
    unfold frame at b
    rw [show j+1+↑(8*m:Nat)=j+↑(8*m:Nat)+1 by omega,
      show j+2+↑(8*m:Nat)=j+↑(8*m:Nat)+2 by omega,
      show j+3+↑(8*m:Nat)=j+↑(8*m:Nat)+3 by omega] at b
    exact b
  intro t ht hit
  by_cases early : t+1<8*m
  · have z : run x t (j+↑(8*m:Nat)-1)=false := by
      have q := empty_cone (s:=t) (k:=j+↑(8*m:Nat)-1-↑t) g (by omega) (by omega)
      rwa [frame,Int.sub_add_cancel] at q
    have k := hit.1 5 (by decide)
    rw [show j+↑(8*m:Nat)-6+↑(5:Nat)=j+↑(8*m:Nat)-1 by omega,z] at k
    contradiction
  have v : Gap (frame x (8*(m-1))) j 8 := by
    have a := shrink g (show 8*(m-1)≤8*m by omega)
    rwa [show 8*m-8*(m-1)=8 by omega] at a
  have u := h.wait (m-1) (fun i a b => g i a (by omega))
  have l := (u.advance v).2.2
  rw [←add,show 8*(m-1)+7=t by omega,frame,
    show j-5+↑t=j+↑(8*m:Nat)-6+↑(0:Nat) by omega] at l
  have k := hit.1 0 (by decide)
  rw [l] at k
  contradiction

theorem prepared (m : Nat) (h : Left x j (arm (8*m))) :
    Header x j := by
  intro i hi
  have a : ∀ k : Fin 6, (35:Nat).testBit k.val=board (5-k.val) := by decide +kernel
  rw [show j-6+↑i=j-1-↑(5-i:Nat) by omega,h,arm.header _ _ (by omega)]
  exact a ⟨i,hi⟩

theorem activated (m : Nat) (h : Left x j (arm (8*m))) (g : Gap x j (8*m)) :
    Ready (run x (8*m)) (j+↑(8*m:Nat)) := by
  have z : Ready (frame x (8*m)) j := by
    rw [show 8*m=2*(4*m) by omega] at h g ⊢
    exact armed _ h g
  intro i
  rw [show j+↑(8*m:Nat)-1-↑i=j-1-↑i+↑(8*m:Nat) by omega]
  exact z i

/-- The first selected bit appears at the stationary site just left
of the encounter. It is a register in a continuing computation. -/
theorem answer (m : Nat) (pos : 0<m) (h : Left x j (arm (8*m))) (g : Gap x j (8*m)) :
    let r := j+16*↑m
    run x (8*m+5) (j+↑(8*m:Nat)-1)=select (x j) (x r) (x (r+1)) (x (r+2)) := by
  have a := (remote (prepared m h) m pos g).1
  rw [frame,show j-6+↑(8*m+5:Nat)=j+↑(8*m:Nat)-1 by omega] at a
  exact a

end Rule30.HeadDispatch
