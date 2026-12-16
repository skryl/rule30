import Rule30.QuickLibrarySteerSwitchTable

namespace Rule30.Quick.Seven.Library.Steer.Switch
open Packet Plan.Packed
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 2048
set_option maxRecDepth 9000
open Duet (Send First flight)

/-! A single command is seven physical cells, at offsets
−9 through −3. The neighboring data register is unconstrained
beyond its known prefix. -/

def stencil (j : Int) (o : Op) : Row := fun i =>
  if j-9≤i ∧ i≤j-3 then o.word.testBit (i-(j-9)).toNat else wall j i

structure Stage (x : Row) (j : Int) (o : Op) (s : Bool) : Prop where
  west : ∀i<j,x i=stencil j o i
  east : Has x j (Duet.length s) (Duet.bits s)

variable {x : Row} {j : Int} {o : Op} {s : Bool}

theorem Stage.lower (h : Stage x j o s) (i : Int) (l : i<j-9) :
    x i=wall j i := by
  rw [h.west _ (by omega),stencil,if_neg (by omega)]

theorem shape (o : Op) (s : Bool) :
    start o s 0=0 ∧ initial o s∈(nodes o s 0).2 ∧
      (nodes o s 0).1=171+Duet.length s ∧
      ∀k : Fin (nodes o s 0).1,(initial o s).testBit k.val=
        if k.val<171 then stencil 0 o (↑k.val-171) else (Duet.bits s).testBit (k.val-171) := by
  cases o <;> cases s <;> decide +kernel

theorem Stage.beginning (h : Stage x j o s) :
    Has x (j-171) (nodes o s 0).1 (initial o s) := by
  intro i l
  obtain ⟨_,_,r,w⟩ := shape o s
  rw [w ⟨i,l⟩]
  dsimp only
  split
  · rw [h.west _ (by omega)]
    simp only [stencil,wall]
    split <;> split <;> first | omega | congr 1 <;> omega
  rw [h.east _ (by omega)];congr 1;omega

theorem Stage.chain (h : Stage x j o s) (i : Nat) (l : i≤count o s) :
    ∃z∈(nodes o s i).2,
      Has (run x (start o s i)) (j-171+↑(start o s i)) (nodes o s i).1 z := by
  induction i with
  | zero =>
    obtain ⟨p,q,_⟩ := shape o s
    rw [p,run,Int.natCast_zero,Int.add_zero]
    exact ⟨_,q,h.beginning⟩
  | succ i ih =>
    obtain ⟨z,w,e⟩ := ih (by omega)
    have a := check o s ⟨i,l⟩
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at a
    have u := Cone.choices e (a.2 z w)
    rw [←run_add,show start o s i+(start o s (i+1)-start o s i)=start o s (i+1) by omega,
      show j-171+↑(start o s i)+↑(start o s (i+1)-start o s i:Nat)=
        j-171+↑(start o s (i+1)) by omega] at u
    exact u

end Rule30.Quick.Seven.Library.Steer.Switch
