import Rule30.ForwardLoomSelvedgeTrim
import Rule30.ForwardLoomBobbinLoad

/-! Replay an arbitrary finite number of Bobbin blocks on the
common period-101 stock. The observation length and the number of
older generated records are independent parameters. -/
namespace Rule30.ForwardLoom.Selvedge.Tag
open HiddenTile.Holly.Home.Nine
open HiddenTile.Ivy.Fifo (line)
open Bobbin (program entry choice clear stride span pads code halt source seed)

def amount (m : Nat) := 2+7*m
def live (d m : Nat) := board (program d) (entry true) (amount m)
def data (d m : Nat) (b : Bool) := if b then live d m else clear (live d m)
def empty (d m : Nat) (b : Bool) (t : Nat) :=
  ∃k,k<m ∧ t=24574+(stride*k+952) ∧ line source (seed d (choice b)) (5*k)=[]

theorem starts (d m : Nat) (b : Bool) :
    Ready (data d m b) (program d) (entry b) (amount m) := by
  cases b
  · have g := initial (program d) (entry true) (amount m)
    constructor
    · intro j l
      change clear (live d m) j=_
      rw [clear,if_neg (by omega)]
      exact g.base j l
    intro j l
    change j<8 at l
    have e : ∀r : Fin 8,(HiddenTile.Holly.data (entry false)).testBit r.val=
        (if (0:Int)+↑r.val=5 then false else (HiddenTile.Holly.data (entry true)).testBit r.val) :=
      by decide
    change _=clear (board _ _ _) _
    rw [clear,e ⟨j,l⟩,g.word j (by change j<11;omega)]
  exact initial _ _ _

theorem patch (d m : Nat) (b : Bool) :
    (∀j : Int,j< -margin (amount m) → data d m b j=background j) ∧
    (∀j : Int,11≤j → data d m b j=false) ∧ data d m b 5=b := by
  refine ⟨(starts d m b).west,?_,?_⟩
  · intro j l
    cases b
    · change clear (live d m) j=false
      rw [clear,if_neg (by omega)]
      exact east _ _ _ j l
    exact east _ _ _ j l
  cases b <;> rfl

theorem single (d m : Nat) (j : Int) (l : j≠5) : data d m true j=data d m false j := by
  change live d m j=clear (live d m) j
  rw [clear,if_neg l]

theorem enabled (d : Nat) (b : Bool) (u : Nat) :
    active (program d u) (state (program d) 0 (entry b) u) ↔
      ∃k,u=2+7*k ∧ b=false ∧ halt d≤k := by
  by_cases h : u<2
  · rw [Bobbin.program,if_pos h]
    exact iff_of_false (fun z => absurd z.1 (by decide)) (by rintro ⟨k,e,_⟩;omega)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt h)
  rw [Bobbin.complete,Bobbin.runAfter,Bobbin.activeAt]
  cases b
  · simp [choice,Bobbin.terminal]
  apply iff_of_false _ (by simp)
  rintro ⟨k,_,e⟩
  exact (Bobbin.live (Or.inl rfl : Bobbin.Live .x) d k).ne e

theorem absent (d : Nat) (b : Bool) (k : Nat) :
    line source (seed d (choice b)) (5*k)=[] ↔ b=false ∧ halt d≤k := by
  cases b
  · simp [choice,Bobbin.vacant,Bobbin.terminal]
  exact iff_of_false (Bobbin.persistent (Or.inl rfl) d _) (by simp)

theorem startsAt (d m : Nat) (b : Bool) (t : Nat) :
    dates (program d) (entry b) (amount m) t ↔ empty d m b t := by
  constructor
  · rintro ⟨u,l,e,h⟩
    obtain ⟨k,rfl,g⟩ := (enabled d b u).mp h
    exact ⟨k,by unfold amount at l;omega,by unfold anchor period at e;unfold stride;omega,
      (absent _ _ _).mpr g⟩
  rintro ⟨k,l,rfl,g⟩
  exact ⟨2+7*k,by unfold amount;omega,by unfold anchor period stride;omega,
    (enabled _ _ _).mpr ⟨k,rfl,(absent _ _ _).mp g⟩⟩

theorem alarm (d m : Nat) (b : Bool) (t : Nat) :
    (found (data d m b) t ↔ empty d m b t) ∧
    (detector.fires (run (data d m b) t) ↔ empty d m b t) := by
  rw [←startsAt]
  exact (starts d m b).alarm t

theorem compare (d m t : Nat) :
    run (data d m true) t sensor≠run (data d m false) t sensor ↔
      ∃k,k<m ∧ halt d≤k ∧ t=24574+(stride*k+1438) := by
  rw [(starts d m true).trace (starts d m false)]
  simp only [mismatch,enabled,Bool.true_eq_false,false_and,and_false,exists_false,
    false_iff,Classical.not_not,true_and]
  constructor
  · rintro ⟨u,l,e,k,rfl,b⟩
    exact ⟨k,by unfold amount at l;omega,b,by unfold period at e;unfold stride;omega⟩
  rintro ⟨k,l,b,rfl⟩
  exact ⟨2+7*k,by unfold amount;omega,by unfold period stride;omega,k,rfl,b⟩

theorem once (d t : Nat) :
    detector.fires (run (data d (halt d+1) false) t) ↔ t=24574+(stride*halt d+952) := by
  rw [(alarm _ _ _ _).2]
  constructor
  · rintro ⟨k,l,rfl,a⟩
    have h := ((absent _ _ _).mp a).2
    rw [show k=halt d by omega]
  exact fun h => ⟨halt d,by omega,h,(absent _ _ _).mpr ⟨rfl,Nat.le_refl _⟩⟩

end Rule30.ForwardLoom.Selvedge.Tag
