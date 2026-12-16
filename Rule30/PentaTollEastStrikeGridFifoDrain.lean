import Rule30.PentaTollEastStrikeGridFifoDrainPath

/-! A strictly post-halt detector on a bounded queue. All eighteen
sensor taps occur after the queue has physically become empty.
The same command repeats every slot and a late listener never needs
a sample from before arrival. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Drain
open Two.Feedback.Five (Held)
set_option Elab.async false
set_option maxHeartbeats 20000000
set_option maxRecDepth 650

def controller : Controller Unit := ⟨fun _ => load,fun _ {_ _ _} h => loadPins h⟩
def supply := controller.supply program
def install := controller.install program 0 1 (Bell.packet 3)
variable {x : Row} {k t : Nat}

theorem runs (h : Held x (supply 0) (Bell.packet 3)) (k : Nat) :
    Held (run x (524288*k)) (supply k) (Bell.packet (held x k)) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [Nat.mul_succ,held,pickup,run_add,run_add]
    exact (cycle (i:=held x k) (y:=supply (k+1))
      ⟨ih.base.trans (controller.assembled program k),ih.data⟩).2.2.2

theorem built (u : List Bool) : install.row u=controller.row program (Bell.packet 3) u :=
  controller.built (p:=program) (n:=0) (r:=1) ⟨by decide,fun _ _ => rfl⟩
    (fun k => (runs (controller.seed program (Bell.packet 3) []) k).base) u

theorem east (u : List Bool) (j : Int) (l : 8≤j) :
    install.row u j=u[(j-8).toNat]?.getD false := by
  rw [built,Controller.row,if_neg (by omega),if_neg (by omega)]

theorem seed (u : List Bool) : Held (install.row u) (supply 0) (Bell.packet 3) := by
  rw [built]
  exact controller.seed program (Bell.packet 3) u

/-- The active singleton zero reads 00 in order 4,5. Only the empty
queue reads 01 there. Both are distinguished on the raw orbit. -/
theorem registers (u : List Bool) (k : Nat) :
    let x := install.row u
    let y := run x (524288*k)
    y 4=(queue x k).headD false ∧
    (y 4=false ∧ y 5=true ↔ queue x k=[]) := by
  dsimp only
  have r := runs (seed u) k
  have h : run (install.row u) (524288*k) 4=
      (Two.Feedback.Five.packet (Bell.packet (held (install.row u) k))).testBit 4 :=
    (r.data 4 (by decide)).symm
  have b : run (install.row u) (524288*k) 5=
      (Two.Feedback.Five.packet (Bell.packet (held (install.row u) k))).testBit 5 :=
    (r.data 5 (by decide)).symm
  rw [h,b]
  exact ⟨(Bell.observe _).1,(Bell.observe _).2.1⟩

theorem readings (u : List Bool) (k : Nat) :
    let x := install.row u
    run x (524288*k+69556) (-8)=empty (held x k) ∧
    Window (run x (524288*k+69537)) (empty (held x k)) ∧
    Sparse.Zone (run x (524288*k+69537)) (empty (held x k)) := by
  dsimp only
  have r := runs (seed u) k
  have s := cycle (i:=held (install.row u) k) (x:=run (install.row u) (524288*k))
    (y:=supply (k+1)) ⟨r.base.trans (controller.assembled program k),r.data⟩
  rw [run_add,run_add]
  exact ⟨s.1,s.2.1,s.2.2.1⟩

theorem profile (u : List Bool) :
    Window.Tracks (install.row u) (fun k => empty (held (install.row u) k)) :=
  fun k => (readings u k).2.1

theorem sparse (u : List Bool) :
    Sparse.Tracks (install.row u) (fun k => empty (held (install.row u) k)) :=
  fun k => (readings u k).2.2

theorem state (x : Row) (k : Nat) : empty (held x k)=true ↔ queue x k=[] :=
  (layout _ false).2.2

theorem pin (u : List Bool) (k : Nat) :
    run (install.row u) (524288*k+69556) (-8)=true ↔ queue (install.row u) k=[] := by
  rw [(readings u k).1,state]

theorem words (u : List Bool) (t : Nat) :
    single (install.row u) t ↔ ∃k,t=524288*k+70515 ∧ queue (install.row u) k=[] := by
  rw [Window.equivalent (profile u),Window.allTicks (profile u)]
  simp only [state]

/-- Complete all-tick characterization. No signal on the terminal
zero. The first positive start is 70515 ticks after the first empty
packet and all taps are taken at or after that start. -/
theorem pulse (u : List Bool) (t : Nat) :
    Sparse.probe (install.row u) t ↔ ∃k,t=524288*k+70515 ∧ queue (install.row u) k=[] :=
  (Sparse.equivalent (sparse u) (profile u) t).trans (words u t)

theorem physical (u : List Bool) (t : Nat) :
    let x := install.row u
    Sparse.probe x t ↔ ∃k,t=524288*k+70515 ∧
      run x (524288*k) 4=false ∧ run x (524288*k) 5=true := by
  dsimp only
  rw [pulse]
  simp only [(registers u _).2]

theorem persists (h : queue x k=[]) (j : Nat) (l : k≤j) : queue x j=[] := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le l
  induction d with
  | zero => exact h
  | succ d ih => rw [←Nat.add_assoc,law,ih (by omega)];rfl

theorem firstEmpty (u : List Bool) (k : Nat)
    (q : queue (install.row u) k=[])
    (l : ∀j,j<k → queue (install.row u) j≠[]) :
    Sparse.probe (install.row u) (524288*k+70515) ∧
      ∀t,t<524288*k+70515 → ¬Sparse.probe (install.row u) t := by
  refine ⟨(pulse u _).mpr ⟨k,rfl,q⟩,?_⟩
  intro t b p
  obtain ⟨j,d,r⟩ := (pulse u t).mp p
  exact l j (by omega) r

theorem strictlyAfter (u : List Bool) (p : Sparse.probe (install.row u) t) :
    ∃k,524288*k<t ∧ queue (install.row u) k=[] ∧
      ∀j,k≤j → queue (install.row u) j=[] := by
  obtain ⟨j,d,q⟩ := (pulse u t).mp p
  exact ⟨j,by omega,q,persists q⟩

theorem detectsEmpty (u : List Bool) :
    (∃t,Sparse.probe (install.row u) t) ↔ ∃k,queue (install.row u) k=[] := by
  constructor
  · rintro ⟨t,p⟩
    obtain ⟨j,_,q,_⟩ := strictlyAfter u p
    exact ⟨j,q⟩
  rintro ⟨j,q⟩
  exact ⟨_,(pulse u _).mpr ⟨j,rfl,q⟩⟩

/-- Any arrival after the first empty packet sees a complete new
report beginning within the next slot. Its last tap is at v+116828. -/
theorem listener (u : List Bool) (q : queue (install.row u) k=[]) (l : 524288*k≤t) :
    ∃v,t≤v ∧ v<t+524288 ∧ v+116828<t+641116 ∧ Sparse.probe (install.row u) v := by
  let j := (t+453772)/524288
  exact ⟨524288*j+70515,by unfold j;omega,by unfold j;omega,by unfold j;omega,
    (pulse u _).mpr ⟨j,rfl,persists q j (by unfold j;omega)⟩⟩

theorem late (u : List Bool) :
    (∃k,queue (install.row u) k=[]) ↔
    ∃s,∀t,s≤t → ∃v,t≤v ∧ v<t+524288 ∧ Sparse.probe (install.row u) v := by
  constructor
  · rintro ⟨j,q⟩
    refine ⟨524288*j,fun t l => ?_⟩
    obtain ⟨v,a,b,_,p⟩ := listener u q l
    exact ⟨v,a,b,p⟩
  rintro ⟨s,h⟩
  obtain ⟨v,_,_,p⟩ := h s (Nat.le_refl _)
  exact (detectsEmpty u).mp ⟨v,p⟩

end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Drain
