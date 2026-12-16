import Rule30.ForwardLoomBobbinBreak

/-! Two quiet startup instructions allow the two raw options
X and W to differ at a single site, with the same eventual
periodic control. No append or stop flag is supplied. -/
namespace Rule30.ForwardLoom.Bobbin
open HiddenTile.Holly (Phase data)
open HiddenTile.Holly.Home.Nine
open HiddenTile.Ivy.Fifo (line)

def choice (b : Bool) : Mode := if b then .x else .w
def entry (b : Bool) : Phase := if b then 6 else 0
def program (d : Nat) : Feed := fun k => if k<2 then opcode 0 else feed d (k-2)
def Loaded (x : Row) (d : Nat) (b : Bool) := Aligned x (program d) 0 (entry b)
def start (x : Row) := run x 24574
def clear (x : Row) : Row := fun j => if j=5 then false else x j

variable {x y : Row} {d : Nat} {b : Bool}

theorem complete (d k : Nat) : program d (2+k)=feed d k := by
  rw [program,if_neg (by omega),Nat.add_sub_cancel_left]

theorem regular (d : Nat) : Repeats (program d) 2 (7*span d) := by
  refine ⟨(repeats d).1,fun k q => ?_⟩
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le q
  rw [Nat.add_assoc,complete,complete,(repeats d).2 _ (Nat.zero_le _)]

theorem initialOptions (d : Nat) :
    ∃e : Encoding,∀b : Bool,Loaded (e.row (List.replicate (entry b).val false)) d b := by
  obtain ⟨a,m,l,_,h⟩ := recurring (regular d)
  refine ⟨install (program d) a m l,fun b => ?_⟩
  have z := h (List.replicate (entry b).val false)
  rwa [reads] at z

theorem Loaded.swap (g : Loaded x d true) : x 5=true ∧ Loaded (clear x) d false := by
  constructor
  · exact (g.word 5 (by decide)).symm
  constructor
  · intro j l
    rw [clear,if_neg (by omega),g.base _ l]
  intro j l
  change j<8 at l
  have e : ∀r : Fin 8,(data (entry false)).testBit r.val=
      (if (0:Int)+↑r.val=5 then false else (data (entry true)).testBit r.val) := by decide
  rw [clear,e ⟨j,l⟩]
  rw [g.word j (by change j<11;omega)]

theorem launch (d : Nat) (b : Bool) :
    state (program d) 0 (entry b) 2=code (choice b) := by
  change effect (opcode 0) (effect (opcode 0) (entry b))=_
  cases b <;> decide +kernel

theorem runAfter (d : Nat) (b : Bool) (k : Nat) :
    state (program d) 0 (entry b) (2+k)=state (feed d) 0 (code (choice b)) k := by
  induction k with
  | zero => exact launch _ _
  | succ k ih =>
    rw [←Nat.add_assoc,state,ih,state,Nat.zero_add,Nat.zero_add,complete]

theorem Loaded.release (g : Loaded x d b) : Ready (start x) d (choice b) := by
  have a := Aligned.after g 2
  have e : supply (program d) 2=supply (feed d) 0 := by
    rw [←Seven.moved]
    have u : Seven.shifted (program d) 2=feed d := funext (complete d)
    rw [u]
  rw [launch,Nat.zero_add,Aligned,e] at a
  exact a

theorem Loaded.alarm (g : Loaded x d b) (t : Nat) :
    (found x t ↔ ∃k,t=24574+(stride*k+952) ∧ line source (seed d (choice b)) (5*k)=[]) ∧
    (detector.fires (run x t) ↔
      ∃k,t=24574+(stride*k+952) ∧ line source (seed d (choice b)) (5*k)=[]) := by
  rw [Aligned.decode g,Aligned.detect g,and_self]
  constructor
  · rintro ⟨n,rfl,u⟩
    by_cases h : n<2
    · have v : HiddenTile.Holly.cost (program d n).pre=0 := by rw [program,if_pos h];rfl
      have := u.1
      omega
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt h)
    rw [complete,runAfter,activeAt] at u
    obtain ⟨k,rfl,e⟩ := u
    exact ⟨k,by unfold anchor period stride;omega,(vacant _ _ _).mpr e⟩
  rintro ⟨k,rfl,e⟩
  refine ⟨2+7*k,by unfold anchor period stride;omega,?_⟩
  rw [complete,runAfter,activeAt]
  exact ⟨k,rfl,(vacant _ _ _).mp e⟩

theorem Loaded.breaks (g : Loaded x d true) (t : Nat) :
    run (clear x) t sensor≠run x t sensor ↔
      ∃k,halt d≤k ∧ t=24574+(stride*k+1438) := by
  by_cases l : t<24574
  · apply iff_of_false _ (by rintro ⟨k,_,e⟩;omega)
    intro e
    apply e
    apply Aligned.trace g.swap.2 g
    intro n q
    have h : n<2 := by unfold period at q;omega
    rw [program,if_pos h]
    exact iff_of_false (fun z => absurd z.1 (by decide)) (fun z => absurd z.1 (by decide))
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt l)
  rw [run_add,run_add x]
  have h : Ready (start (clear x)) d .w := g.swap.2.release
  have a : Ready (start x) d .x := g.release
  change run (start (clear x)) u sensor≠run (start x) u sensor ↔ _
  rw [h.loss a (Or.inl rfl),missing]
  simp [vacant,terminal,and_comm]

end Rule30.ForwardLoom.Bobbin
