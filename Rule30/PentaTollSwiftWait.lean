import Rule30.PentaTollSwiftCold

/-! Both registers start low in every test. The right-hand period
can be selected after the finite eastern word has been fixed. -/
namespace Rule30.Penta.Toll.Swift.Idle
set_option Elab.async false
variable {p : Program} {x y : Row} {d n t : Nat}

def First (p : Program) (x : Row) (n : Nat) :=
  (∀j,j<n → receive p x j=false) ∧ receive p x n=true

def Timers (p : Program) (d : Nat) :=
  ∃r,r<d ∧ ∀k,
    let n := d*(k+1)+r
    ∃w : List Bool,w.length=length*n ∧ ∀east,First p ((input p d east).row w) n

def Silent (p : Program) (d : Nat) :=
  ∃y : Row,Fits y p ∧ (∀i,receive p y i=false) ∧
    ∀w t : Nat,∃n,∃v : List Bool,t<n ∧ v.length=length*n+w ∧ ∀east,
      let z := (input p d east).row v
      Near (8+w) z y ∧ First p z n

theorem Trial.finite (q : Trial x p d false t n) (r : Repeats p d) :
    ∃w : List Bool,w.length=length*n ∧ ∀east,First p ((input p d east).row w) n := by
  obtain ⟨i,_,h⟩ := q
  have e : Fits (scene x (d*i)) p := (h _ (fun _ _ => rfl)).1
  exact ⟨eastWord (scene x (d*i)) (length*n),eastLength _ _,fun east =>
    (h _ (splice r e east _)).2⟩

theorem tests (r : Repeats p d) (e : Fits x p)
    (live : ∀t,∃i,t≤i ∧ receive p x i=true) (b : Dense x p d 8 x) :
    Timers p d ∧ Silent p d := by
  obtain ⟨y,g,f⟩ := limitFrom b
  have head : Near 8 y x := fun _ l => (g _ l).symm
  have installed : Fits y p := head.ready e
  have z : y 5=false := by
    have l := (installed.data 0).2
    rw [Nat.mul_zero,run,carry] at l
    exact l
  constructor
  · obtain ⟨a,l,h⟩ := delaysFrom r e live f
    rw [z] at h
    exact ⟨a,l,fun k => (h k 0).finite r⟩
  refine ⟨y,installed,silent r f,?_⟩
  intro w t
  obtain ⟨i,n,_,l,a,h,u⟩ := wakes f live w t
  have near : Near 8 (scene x (d*i)) y := fun _ q => (a _ (by omega)).symm
  have q : Fits (scene x (d*i)) p := near.ready installed
  refine ⟨n,eastWord (scene x (d*i)) (length*n+w),l,eastLength _ _,?_⟩
  intro east
  have v := splice r q east (length*n+w)
  exact ⟨fun j b => (v j (by unfold length at *;omega)).trans (a j b).symm,
    replay r (by omega) h u (by omega) v⟩

end Rule30.Penta.Toll.Swift.Idle
