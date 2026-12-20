import Rule30.BobbinRelayTurn

/-!
Change just the returned head cell on a diagnostic copy, without
restarting the program or editing the incoming command. A first
request now misses both reports. A failed trial gives both reports
instead. This test holds at every active trial on one fixed layout.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay
open HiddenTile.Holly
open HiddenTile.Holly.Home
open HiddenTile.Holly.Home.Four
open HiddenTile.Holly.Home.Four.Station
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxRecDepth 5500
set_option maxHeartbeats 750000

def test (w : Word) (k : Nat) (p : Bool) := Hub.replace (run (row w) (contact k)) 2571 p
def trial (b : Bool) (k : Nat) (p : Bool) := Hub.replace (run (start b k) 64012) 2571 p
def Since (t : Nat) := t=76027 ∨ t=76027+period

variable {w : Word} {k t : Nat} {p : Bool} {i : Int}

theorem exactRow (g : Clear w k) : test w k false=run (row w) (contact k) := by
  have a := (installed g).2.1
  change run (row w) (contact k) 2571=false at a
  funext j
  rw [test,Hub.replace]
  split
  · subst j;exact a.symm
  rfl

theorem oneSite (g : Clear w k) (j : Int) :
    test w k true j≠run (row w) (contact k) j ↔ j=2571 := by
  rw [←exactRow g]
  by_cases h : j=2571 <;> simp [test,Hub.replace,h]

theorem restored (b : Bool) (k : Nat) (p : Bool) :
    Station.Ready (run (trial b k p) 5525) repeatN 0 (code (b ^^ p)) := by
  have h : run (start b k) 64012 2571=false := by
    rw [start,←run_add]
    exact zeroPin _ _
  cases p
  · have a : trial b k false=run (start b k) 64012 := by
      funext j
      rw [trial,Hub.replace]
      split
      · subst j;exact h.symm
      rfl
    rw [a,←run_add,Bool.xor_false]
    exact back _ _
  rw [show trial b k true=Station.patch (start b k) by rw [Station.patch,h];rfl]
  have e : Station.next b (edited 0)=code (b ^^ true) := by cases b <;> rfl
  rw [←e]
  exact (stage b k).altered

theorem aligned (g : Clear w k) (h : edge (k+1)<i-↑t-↑(contact k)) :
    run (test w k p) t i=run (trial (letter w k) k p) t i := by
  apply light_cone
  intro j l _
  rw [test,trial,Hub.replace,Hub.replace,start,←run_add]
  split
  · rfl
  exact localRow g (by omega)

theorem signal (g : Clear w k) (p : Bool) (h : t≤76027+period) :
    detector.fires (run (test w k p) t) ↔ (letter w k ^^ p)=true ∧ Since t := by
  have eq : detector.fires (run (test w k p) t) ↔
      detector.fires (run (trial (letter w k) k p) t) := by
    rw [fires,fires]
    exact forall_congr' fun i => imp_congr_right fun l => imp_congr_right fun u => by
      rw [aligned g (by rw [address];unfold contact turn period;unfold period at h;omega)]
  rw [eq,Loop.observe (restored (letter w k) k p) (by decide)]
  cases letter w k ^^ p
  · simp only [code,Bool.false_eq_true,if_false,survives,false_and,and_false]
    simp
  simp only [code,if_true,atRest,true_and]
  unfold anchor Since period at *
  constructor
  · rintro ⟨j,z,r⟩
    omega
  rintro (a|a)
  · exact ⟨1,a,by decide⟩
  exact ⟨2,a,by decide⟩

theorem decision (g : Clear w k) (p : Bool) :
    run (test w k p) 5525 7=(!(letter w k ^^ p)) ∧
    run (test w k p) (5525+period) 4=(letter w k ^^ p) := by
  have a := (restored (letter w k) k p).cells.2.2
  have b := (restored (letter w k) k p).advance.cells.1
  rw [←run_add] at b
  rw [aligned g (by rw [address];unfold contact turn period;omega),
      aligned g (by rw [address];unfold contact turn period;omega),a,b]
  cases letter w k ^^ p <;> decide

theorem witness (g : Clear w (k+2)) :
    admit (row w) false (3*k+2)=run (row w) (contact (k+2)) 2571 ∧
    ∀ j:Nat, j≤1 →
      (detector.fires (run (row w) (date (k+2)+period*j)) ↔ letter w (k+2)=true) ∧
      (detector.fires (run (test w (k+2) true) (76027+period*j)) ↔ letter w (k+2)=false) := by
  refine ⟨previous g,fun j l => ?_⟩
  rcases (show j=0 ∨ j=1 by omega) with h|h <;> subst j <;>
    rw [(report g (by simp)).1,signal g _ (by simp)] <;> simp [Due,Since]

end Rule30.ForwardLoom.Bobbin.Relay
