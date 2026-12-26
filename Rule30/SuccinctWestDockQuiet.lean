import Rule30.SuccinctWestPacketMark
import Rule30.Simulation
import Rule30.HiddenTileRestartInverse

/-! The detector asks only whether five fixed sites are all low.
No translation or time phase of the eastern stock contains this word.
A stationary alternating western half ending in a high pins site zero
indefinitely, for every possible eastern continuation. -/
namespace Rule30.Succinct.West.Wave.Dock
open Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 9000000

def alarm : Detector := ⟨0,List.replicate 5 false,by decide⟩

theorem fires (x : Row) :
    alarm.fires x ↔ ∀i : Nat,i<5 → x ↑i=false := by
  simp only [Detector.fires,alarm,List.length_replicate,Int.zero_add,
    List.get_eq_getElem,List.getElem_replicate]
  exact ⟨fun h i l => h ⟨i,l⟩,fun h i => h i.val i.isLt⟩

theorem forbidden : ∀s : Fin 67,∀j : Fin 8,¬∀i : Fin 5,
    (evolve (word (pattern 4 s.val) (↑i.val-↑j.val) (2*j.val+1)) j.val).testBit 0=false := by
  decide +kernel

theorem dark (s : Int) (t : Nat) : ¬alarm.fires (run (pattern 4 s) t) := by
  let a : Fin 67 := ⟨((s+(t/8:Nat))%67).toNat,by omega⟩
  let j : Fin 8 := ⟨t%8,by omega⟩
  have w : pattern 4 (s+↑(t/8:Nat))=pattern 4 (↑a.val) := by
    funext i
    unfold pattern
    change Barrier.blue.testBit (((s+↑(t/8:Nat)+i)%67).toNat)=
      Barrier.blue.testBit (((↑a.val+i)%67).toNat)
    congr 2
    unfold a
    dsimp
    omega
  rw [fires]
  intro e
  apply forbidden a j
  intro i
  rw [←sample]
  have z := e i.val i.isLt
  conv at z => lhs;arg 2;rw [show t=8*(t/8)+j.val by unfold j;dsimp;omega]
  rw [run_add,Packet.drift,w] at z
  exact z

theorem prior {x : Row} (s : Int) (t : Nat)
    (h : ∀i : Int,-↑t≤i → x i=pattern 4 s i) : ¬alarm.fires (run x t) := by
  intro g
  apply dark s t
  rw [fires] at g ⊢
  intro i l
  rw [←g i l]
  symm
  exact light_cone fun j b _ => h j (by omega)

def stripe (i : Int) := decide (i%2=0)

theorem muted {x : Row} (h : ∀i≤(0:Int),x i=stripe i) (t : Nat) :
    run x t 0=true ∧ ¬alarm.fires (run x t) := by
  have a : HiddenTile.Restart.Bar x 0 (-↑t) 0 :=
    fun i _ l => h i l
  have z : run x t 0=true := by simpa using a.move (by decide) t 0 (by omega) (by decide)
  refine ⟨z,fun g => ?_⟩
  have e : run x t 0=false := (fires _).mp g 0 (by decide)
  rw [z] at e
  contradiction

end Rule30.Succinct.West.Wave.Dock
