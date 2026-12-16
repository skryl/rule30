import Rule30.QuickLibrarySteerDuetTable

namespace Rule30.Quick.Seven.Library.Steer.Duet
open Packet Plan.Packed
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 2048
set_option maxRecDepth 9000

/-! The westbound symbols restore their entire prefix
including the shifted periodic half-line. -/

variable {x : Row} {j : Int} {s : Bool}

theorem Send.protected (h : Send x j s) (t : Nat) (i : Int) (l : i+↑t<j) :
    run x t i=wall (j+25*↑t) i := by
  rw [←run_wall]
  exact light_cone (fun k _ _ => h.below k (by omega))

theorem Send.next (h : Send x j s) :
    Send (run x (period s)) (j-↑(distance s)) s := by
  obtain ⟨z,m,e⟩ := h.chain (count s) (Nat.le_refl _)
  have a : ∀b : Bool,start b (count b)=period b ∧ (data b (count b)).2=[finish b] ∧
      (data b (count b)).1+distance b=period b+length b ∧ distance b<period b ∧
      ∀k : Fin (data b (count b)).1,(finish b).testBit k.val=
        if k.val+distance b<period b then base (↑k.val-↑(period b)+↑(distance b))
        else (bits b).testBit (k.val+distance b-period b) := by decide +kernel
  obtain ⟨p,q,r,l,w⟩ := a s
  rw [q,List.mem_singleton] at m
  rw [m,p] at e
  constructor
  · intro i u
    by_cases g : i+↑(period s)<j
    · rw [h.protected _ _ g]
      unfold wall base
      cases s <;> simp only [period,distance,Bool.false_eq_true,if_false,if_true] <;> congr 2 <;> omega
    let k := (i-j+↑(period s)).toNat
    have v : k+distance s<period s ∧ j-↑(2*period s:Nat)+↑(period s)+↑k=i :=
      by unfold k;omega
    have y := e k (by omega)
    rw [v.2,w ⟨k,by omega⟩,if_pos v.1] at y
    rw [←y,wall];congr 1;dsimp;omega
  intro i u
  let k := i+period s-distance s
  have v : k+distance s=i+period s ∧ j-↑(2*period s:Nat)+↑(period s)+↑k=
    j-↑(distance s)+↑i := by unfold k;omega
  have y := e k (by omega)
  rw [v.2,w ⟨k,by omega⟩,if_neg (by dsimp;omega)] at y
  exact (congrArg (bits s).testBit (by dsimp;omega)).trans y

theorem Send.repeats (h : Send x j s) (i : Nat) :
    Send (run x (period s*i)) (j-↑(distance s*i:Nat)) s := by
  induction i with
  | zero => simpa [run]
  | succ i ih =>
    rw [Nat.mul_succ,Nat.mul_succ,run_add,Int.natCast_add,←Int.sub_sub]
    exact ih.next

theorem fast (h : Present x j false) : Send x j false := ⟨h.below,h.window⟩

theorem slow (h : ∀i<j,x i=wall j i) (v : Has x j 11 0x306) (i : Nat) :
    Send (run x (38*i)) (j-↑(9*i:Nat)) true := (Send.repeats (s:=true) ⟨h,v⟩ i)

end Rule30.Quick.Seven.Library.Steer.Duet
