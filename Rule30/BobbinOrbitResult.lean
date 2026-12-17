import Rule30.BobbinOrbitRead

/-!
One fixed stationary return. On the unmodified run the same active
positions repeatedly show X, P and Z, and the whole live tape can
be read at every sweep boundary. On a second ordinary input the
first contact selects H instead. The later changes below are tests
on separate copies of the live run.
-/
namespace Rule30.ForwardLoom.Bobbin.Orbit
open HiddenTile.Ivy.Fifo (Word line)
open HiddenTile.Holly.Home (detector period)
set_option Elab.async false
set_option maxRecDepth 5500
set_option maxHeartbeats 450000

theorem ordinary (b : Bool) :
    let z := row b
    z 2571=b ∧ first z=switch b ∧
    (∀ t, line source (seed 0 b) t=[] ↔ b=true ∧ 32≤t) ∧
    (∀ t, detector.fires (run z t) ↔ b=true ∧ ∃r,t=76027+period*r) ∧
    ((∃ t,line source (seed 0 b) t=[]) ↔ detector.eventually z) :=
  ⟨(input b).1,(input b).2,decision 0 b,alarm b,physical b⟩

theorem complete (k : Nat) :
    let z := register k
    let a := endSite k
    Last z a ∧
    At (seed 0 false) (mark 0 k) 4 (tape z a) ∧
    (tape z a).length=5*(k/3+1) ∧
    At (seed 0 false) (mark 0 k+5*(k/3)) 4
      (glyph z++records z k k) ∧
    (∀ i<k, ticket z k i=issue (row false) i) ∧
    (∀ i<k, ticket (register (k+1)) (k+1) i=ticket z k i) ∧
    (ticket (register (k+1)) (k+1) k=Y ↔ k%3=2) :=
  ⟨measured k,entire k (measured k),changedLength k,reload k,
    fun _ l => archived l,fun _ l => previous l,reprint.2⟩

theorem shifted (k : Nat) :
    let u := run (branchRow k true) 301
    let a := endSite (3*k)
    (∀ j,branchRow k true j≠contactRow k j ↔ j=2571) ∧
    (tape (register (3*k)) a=copies Y k++X) ∧
    (tape u a=copies Y k++H) ∧
    At (seed 0 false) (mark 0 (3*k)) 4 (bank k X) ∧
    At (seed 0 false) (mark 0 (3*k)+5*k+4) 3 (false::bank k P) ∧
    At (seed k true) (4+5*k+4) 3 (true::bank k P) ∧
    (∀ t,line source (seed k true) t=[] ↔ 4+cost k≤t) ∧
    (∀ t,detector.fires (run (branchRow k true) t) ↔ ∃r,t=76027+period*r) := by
  have h := (cut k false).2
  rw [unchanged,contactRow,←run_add] at h
  have q := checkpoint 0 k
  have v := contact 0 k
  rw [Nat.zero_add] at q v
  exact ⟨toggled k,h,(cut k true).2,q,v,(branch k true (start k true)).1,
    exhausts _ (start k true),fun t => ((response k true).2.2 t).trans (and_iff_right rfl)⟩

theorem scalable (recordsRequired delay : Nat) :
    ∃ k, delay<visit k ∧
      (∀ i<recordsRequired, serial i<k ∧
        ∀ b, block (branchRow k b) (address (serial i) (visit k))=Y) ∧
      (∀ i<recordsRequired, ∀ j : Int, address (serial i) (visit k)≤j → row false j=false) ∧
      (∀ i j, i<j → j<recordsRequired →
        address (serial j) (visit k)+4<address (serial i) (visit k)) ∧
      (∀ t,¬detector.fires (run (row false) t)) ∧
      detector.fires (run (branchRow k true) 76027) := by
  obtain ⟨k,h,g⟩ := simultaneous recordsRequired delay
  refine ⟨k,by unfold visit stamp period;omega,
    fun i l => ⟨(g i l).1,(g i l).2.1⟩,fun i l => (g i l).2.2,?_,?_,?_⟩
  · intro i j l _
    have a := ordered l
    have z := spacing (serial i) (serial j) (visit k)
    omega
  · intro t
    rw [alarm]
    simp
  exact ((response k true).2.2 _).mpr ⟨rfl,0,rfl⟩

end Rule30.ForwardLoom.Bobbin.Orbit
