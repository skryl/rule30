import Rule30.CouplerBeatBand

/-! Check for two consecutive zeros at a fixed site on every tick.
Exactly the first low of the single control causes the first pair. -/
namespace Rule30.Coupler.Beat
open Center.Reverse (word short crop)
open Center (word_bit driven)
set_option maxRecDepth 8192
set_option maxHeartbeats 460000
set_option Elab.async false

variable {x y : Row} {a b p i : Int} {n k m t : Nat}

def Through (x : Row) (a : Int) (k : Nat) := ∀j<k,¬Low x a j

theorem ready (h : Ready x a) (g : Through x a k) : Ready (run x (8*k)) a := by
  induction k with
  | zero => simpa [run] using h
  | succ k ih =>
    have w := ih (fun j l => g j (by omega))
    rw [Nat.mul_succ,run_add]
    apply restore w
    cases e : run x (8*k) (a+3) with
    | true => rfl
    | false => exact False.elim (g k (by omega) e)

theorem follows (h : Ready x a) (g : Through x a k) (l : t<8*(k+1)) :
    run x t (a-1)=run (clock a 0) t (a-1) := by
  have y := ready h (k:=t/8) (fun j d => g j (by omega))
  have w := steady y (t:=t%8) (by omega)
  rw [←run_add,show 8*(t/8)+t%8=t by omega] at w
  rw [w,orbit,clock,clock]
  exact same (by omega)

theorem protectedTime (h : Ready x a) (g : Through x a k) (l : t<8*(k+1)) :
    ¬Pair x (a-1) t := by
  rintro ⟨p,u,v⟩
  rw [follows h g (by omega : t-1<8*(k+1))] at u
  rw [follows h g l] at v
  exact silent a t ⟨p,u,v⟩

theorem report (h : Ready x a) (g : Through x a k) :
    Pair x (a-1) (8*(k+1)) ↔ Low x a k := by
  have f := ready h g
  have z : run x (8*(k+1)-1) (a-1)=false := by
    rw [show 8*(k+1)-1=8*k+7 by omega,run_add,steady f (by decide),clock,
      show a-1-a=(-1:Int) by omega]
    rfl
  rw [Pair,z,Nat.mul_succ,run_add,read f]
  exact ⟨fun p => p.2.2,fun u => ⟨by omega,rfl,u⟩⟩

theorem timed (h : Ready x a) (g : FirstLow x a k) :
    FirstPair x (a-1) (8*(k+1)) :=
  ⟨(report h g.2).mpr g.1,fun _ l => protectedTime h g.2 l⟩

theorem earlier (g : Low x a k) : ∃j,j≤k ∧ FirstLow x a j := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases e : ∃j,j<k ∧ Low x a j
    · obtain ⟨j,d,f⟩ := e
      obtain ⟨i,l,r⟩ := ih _ d f
      exact ⟨i,by omega,r⟩
    exact ⟨k,by omega,g,fun j l r => e ⟨_,l,r⟩⟩

theorem source (h : Ready x a) (e : Pair x (a-1) t) :
    ∃j,FirstLow x a j ∧ 8*(j+1)≤t := by
  have g : ∃k,k<t/8 ∧ Low x a k := by
    apply Classical.byContradiction
    intro d
    exact protectedTime h (k:=t/8) (fun j l u => d ⟨_,l,u⟩) (by omega : t<8*(t/8+1)) e
  obtain ⟨k,q,r⟩ := g
  obtain ⟨j,f,b⟩ := earlier r
  exact ⟨j,b,by omega⟩

theorem exactTime (h : Ready x a) :
    FirstPair x (a-1) t ↔ ∃k,FirstLow x a k ∧ t=8*(k+1) := by
  constructor
  · intro e
    obtain ⟨j,r,d⟩ := source h e.1
    exact ⟨j,r,Nat.le_antisymm (Nat.le_of_not_gt (fun l => e.2 _ l (timed h r).1)) d⟩
  rintro ⟨j,d,rfl⟩
  exact timed h d

theorem occurs (h : Ready x a) : (∃t,Pair x (a-1) t) ↔ ∃k,Low x a k := by
  constructor
  · rintro ⟨t,v⟩
    obtain ⟨k,g,_⟩ := source h v
    exact ⟨k,g.1⟩
  rintro ⟨k,v⟩
  obtain ⟨j,_,f⟩ := earlier v
  exact ⟨_,(timed h f).1⟩

end Rule30.Coupler.Beat
