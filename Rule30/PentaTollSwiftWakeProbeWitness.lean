import Rule30.PentaTollSwiftWakeProbeHold

/-!
Two ordinary finite rows differ at just the low counter bit.
No observation changes either run. One first update computes a zero,
the other a one, at the very same site. The low output is followed
by two reports every eight ticks. The high output stays silent.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Stream.Reach.Probe
set_option Elab.async false
set_option maxHeartbeats 2100000

def on := board true false true [true]
def off := board false false true [true]
def switch := flip (run on 1) (-1)

theorem starts : Ready on true false true ∧ Ready off false false true :=
  ⟨ready _ _ _ _,ready _ _ _ _⟩

theorem difference : on 0=true ∧ off 0=false ∧ ∀ i,i≠0 → on i=off i := by
  refine ⟨rfl,rfl,fun i l => ?_⟩
  rw [on,off,board,board]
  split
  · rfl
  rw [row,row]
  split
  · have a : (-i).toNat=(-i).toNat-1+1 := by omega
    rw [a,List.getElem?_cons_succ,List.getElem?_cons_succ]
  rfl

theorem signals (t : Nat) :
    (Alarm (run on t) (↑t) ↔ (3+t)%8<2) ∧ ¬ Alarm (run off t) (↑t) := by
  rw [starts.1.alarm,starts.2.alarm]
  change (false=false ∧ (3+t)%8<2 ↔ (3+t)%8<2) ∧ ¬ (true=false ∧ _)
  simp

theorem generated :
    run on 1 (-1)=false ∧ run off 1 (-1)=true ∧
    run switch 2 (-1)≠run on 3 (-1) ∧
    ∀ u,¬Alarm (run switch u) (↑(1+u:Nat)) := by
  refine ⟨starts.1.generated.1,starts.2.generated.1,starts.1.immediate.mpr (by decide),?_⟩
  intro u
  rw [switch,starts.1.afterFirst]
  simp [latch]

theorem aligned : on=Ruler.frame (row []) 3 := by
  have edge : Center.Edge (row []) 3 :=
    ⟨(mark []).2.2.1,fun i l => zeroPrefix i (by omega)⟩
  funext i
  by_cases hi : 3<i
  · rw [starts.1.2.1 i hi,(Rotor.Front.Pair.Compass.Pulse.dark (mark []).2.2.2 3).2 i hi]
  by_cases lo : i< -3
  · rw [on,clear _ _ _ _ i (by simp;omega),Ruler.frame,(edge.after 3).2 _ (by omega)]
  have v : i= -3 ∨ i= -2 ∨ i= -1 ∨ i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
  rcases v with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem later (s : Nat) (i : Int) :
    run on s i=run (row []) (3+s) (i+3) := by
  have g := congrFun (Ruler.add (row []) 3 s) (i-↑s)
  rw [←aligned,Ruler.frame,Ruler.frame,Int.sub_add_cancel,
    show i-↑s+↑(3+s:Nat)=i+3 by omega] at g
  exact g.symm

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Stream.Reach.Probe
