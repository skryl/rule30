import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareAgeTwice

/-! The two bits of the detector are a selector and an operand for
a physical write. The leading difference picks either an inversion
of that write or an overwrite, with a distinct second output. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Timer.Launch.Age

def port (x : Row) (t : Nat) (i : Int) := Rule30.run x t (-2-↑t+i)

def data (x : Row) (t : Nat) := port x t 0

def selector (x : Row) (t : Nat) := port x t (-1)

def target (x : Row) (t : Nat) := port x t (-2)

theorem sensors (x : Row) (t : Nat) : gate x t=(selector x t,target x t) := by
  unfold gate read Marker.slice selector target port
  rw [show (-3:Int)-↑t-↑(0:Nat)= -2-↑t+ -1 by omega,
    show (-3:Int)-↑t-↑(1:Nat)= -2-↑t+ -2 by omega]

theorem wire (x : Row) (t : Nat) (i : Int) :
    port x (t+1) i=localRule (port x t (i-2)) (port x t (i-1)) (port x t i) := by
  unfold port
  rw [Rule30.run,Rule30.step]
  congr 2 <;> omega

theorem write (x : Row) (t : Nat) :
    data x (t+1)=(target x t ^^ (selector x t || data x t)) :=
  wire x t 0

private theorem quietBefore {x : Row} {t : Nat} (h : first x t) {i : Nat} (l : i<t) :
    gate x i=idle i := Classical.byContradiction (h.2 i l)

theorem before {x y : Row} {t : Nat} (a : first x t) (b : ∀i,gate y i=idle i)
    (p : x (-2)=y (-2)) (q : x (-1)=y (-1)) {i : Nat} (l : i≤t) :
    data x i=data y i ∧ port x i 1=port y i 1 := by
  induction i with
  | zero => exact ⟨p,q⟩
  | succ i ih =>
    obtain ⟨f,g⟩ := ih (by omega)
    have z := (quietBefore a (i:=i) (by omega)).trans (b i).symm
    rw [sensors,sensors,Prod.mk.injEq] at z
    constructor
    · rw [write,write,z.1,z.2,f]
    rw [wire,wire]
    change localRule (selector x i) (data x i) (port x i 1)=
      localRule (selector y i) (data y i) (port y i 1)
    rw [z.1,f,g]

theorem act {x y : Row} {t : Nat} (a : first x t) (b : ∀i,gate y i=idle i)
    (p : x (-2)=y (-2)) (q : x (-1)=y (-1)) :
    (selector x t=false ∧ data x (t+1)=(!data y (t+1))) ∨
    (selector x t=true ∧ data x (t+1)=(!target x t) ∧
      port x (t+1) 1=(!port y (t+1) 1)) := by
  obtain ⟨f,g⟩ := before a b p q (Nat.le_refl _)
  have z := a.1
  have h := b t
  rw [sensors,idle,Prod.mk.injEq] at h
  rw [changed,sensors,idle,←h.2] at z
  rw [write,write,wire x t 1,wire y t 1]
  change selector x t=false ∧ _ ∨ selector x t=true ∧ _ ∧
    localRule (selector x t) (data x t) (port x t 1)=
      (!localRule (selector y t) (data y t) (port y t 1))
  rw [h.1,f,g]
  generalize selector x t=d at z ⊢
  generalize target x t=u at z ⊢
  generalize target y t=v at z ⊢
  generalize data y t=r
  generalize port y t 1=k
  cases d <;> cases u <;> cases v <;> cases r <;> cases k <;> first | decide | exact False.elim (z rfl)

theorem alignedAction {s : Source} {n j : Nat} (r : rank s n j) :
    let t := j/2
    let x := word s n
    let y := word s 0
    (selector x t=false ∧ data x (t+1)=(!data y (t+1))) ∨
    (selector x t=true ∧ data x (t+1)=(!target x t) ∧
      port x (t+1) 1=(!port y (t+1) 1)) :=
  act (arrival (localDepth r)) (quiet s) (r.2 _ (by omega)).symm (r.2 _ (by omega)).symm

end Rule30.WriteChain.Strip.Head.Train.Compare.Timer.Launch.Age
