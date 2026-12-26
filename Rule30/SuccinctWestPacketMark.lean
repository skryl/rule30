import Rule30.SuccinctWestPacketRun
import Rule30.SuccinctWestSharp

/-! An intrinsic first-arrival mark at sites 6 through 12. The
Boolean result is at site zero when the mark appears. The mark
records completion on both outcomes and is not a halting test. -/
namespace Rule30.Succinct.West.Wave.Packet
open Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 13000000

def Mark (x : Row) := ∀i : Nat,i<7 → x (6+↑i)=(4:Nat).testBit i

theorem forbidden : ∀s : Fin 67,∀j : Fin 8,¬∀i : Fin 7,
    (evolve (word (pattern 4 s.val) (6+↑i.val-↑j.val) (2*j.val+1)) j.val).testBit 0 =
      (4:Nat).testBit i.val := by
  decide +kernel

theorem background (k : Nat) :
    run stock (8*k)=pattern 4 (-4+↑k) := by
  have eq : stock=pattern 4 (-4) := by
    funext i
    unfold stock supply pattern
    rw [show 3+(i-7)= -4+i by omega]
  rw [eq,drift]

theorem quiet (t : Nat) : ¬Mark (run stock t) := by
  let s : Fin 67 := ⟨((-4+(t/8:Nat):Int)%67).toNat,by omega⟩
  let j : Fin 8 := ⟨t%8,by omega⟩
  have w : pattern 4 (-4+↑(t/8:Nat))=pattern 4 (↑s.val) := by
    funext i
    unfold pattern
    change Barrier.blue.testBit (((-4+↑(t/8:Nat)+i)%67).toNat)=
      Barrier.blue.testBit (((↑s.val+i)%67).toNat)
    congr 2
    unfold s
    dsimp
    omega
  have h := forbidden s j
  intro e
  apply h
  intro i
  rw [←sample]
  have z := e i.val i.isLt
  conv at z => lhs;arg 2;rw [show t=8*(t/8)+j.val by unfold j;dsimp;omega]
  rw [run_add,background,w] at z
  exact z

theorem prior (k t : Nat) (u v r f g : Bool) (e : t<delay k) :
    ¬Mark (run (send k u v r f g) t) := by
  intro h
  apply quiet t
  intro i l
  rw [←h i l]
  symm
  exact light_cone fun _ a _ => support _ _ (by unfold site;omega)

theorem hit {x : Row} {u v r f g : Bool} (h : Holds x 0 u v r f g) : Mark x := by
  intro i l
  cases i with
  | zero => exact (pins h).2.2.2.2.2.2
  | succ i =>
    rw [show (6:Int)+↑(i+1:Nat)=0+7+↑i by omega,h.2]
    have s : ∀n : Fin 6,supply ↑n.val=(4:Nat).testBit (n.val+1) := by decide +kernel
    exact s ⟨i,by omega⟩

theorem arrival (k : Nat) (u v r f g : Bool) :
    let x := send k u v r f g
    (∀t<delay k,¬Mark (run x t)) ∧ Mark (run x (delay k)) ∧
      run x (delay k) 0=(g ^^ (u && v)) :=
  ⟨fun t h => prior k t u v r f g h,hit (receive k u v r f g),(pins (receive k u v r f g)).1⟩

end Rule30.Succinct.West.Wave.Packet
