import Rule30.QuickLibrarySteerSwitchStage

namespace Rule30.Quick.Seven.Library.Steer.Switch
open Packet Plan.Packed
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 2048
set_option maxRecDepth 9000
open Duet (Send First flight)

/-! Each instruction restores one of the two Duet
packets at displacement −30. -/

theorem last (o : Op) (s : Bool) :
    start o s (count o s)=81 ∧
    (nodes o s (count o s)).2=[finalCode o s] ∧
    (nodes o s (count o s)).1=60+Duet.length (o.act s) ∧
    ∀k : Fin (nodes o s (count o s)).1,(finalCode o s).testBit k.val=
      if k.val<60 then base (↑k.val-60)
      else (Duet.bits (o.act s)).testBit (k.val-60) := by
  cases o <;> cases s <;> decide +kernel

variable {x : Row} {j : Int} {o : Op} {s : Bool}

theorem aligns (j : Int) : run (wall j) 81=wall (j-30) := by
  rw [run_wall]
  funext i
  unfold wall base;congr 2;omega

theorem Stage.step (h : Stage x j o s) : Send (run x 81) (j-30) (o.act s) := by
  obtain ⟨z,p,v⟩ := h.chain (count o s) (Nat.le_refl _)
  obtain ⟨e,m,l,w⟩ := last o s
  rw [m,List.mem_singleton] at p
  rw [e,p] at v
  constructor
  · intro i u
    by_cases b : i<j-90
    · rw [←aligns]
      exact light_cone (fun k _ _ => h.lower k (by omega))
    let k := (i-(j-90)).toNat
    have f : k<60 ∧ j-171+↑(81:Nat)+↑k=i := by unfold k;omega
    have y := v k (by omega)
    rw [f.2,w ⟨k,by omega⟩,if_pos f.1] at y
    rw [←y,wall];congr 1;dsimp;omega
  intro i u
  have q := v (60+i) (by omega)
  rw [show j-171+↑(81:Nat)+↑(60+i:Nat)=j-30+↑i by omega,
    w ⟨60+i,by omega⟩,if_neg (by dsimp;omega)] at q
  simpa only [Nat.add_sub_cancel_left] using q

end Rule30.Quick.Seven.Library.Steer.Switch
