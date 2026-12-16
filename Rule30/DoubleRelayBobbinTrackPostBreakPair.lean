import Rule30.DoubleRelayBobbinTrackPostBreak
import Rule30.TrackOriginRoot

/-! Two forms of the stationary recurrent detector. Each compares
four raw bits. Neither has an input phase or an arming clock. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Breach
open Cable.Ferry (Held)
set_option Elab.async false

def mismatch (x y : Row) (i : Int) := x i≠y i ∨ x (i-1)≠y (i-1)

def beat (x : Row) (i : Int) (t : Nat) :=
  mismatch (run x t) (run x (t+440)) i

def gap (x : Row) (i : Int) :=
  x i ≠ x (i-120) ∨ x (i-1) ≠ x (i-121)

def frequent (f : Nat → Prop) := ∀M,∃t,M≤t ∧ f t

variable {x y : Row} {m a i : Int}

theorem revealed (u : x a≠y a) (l : a<i) :
    ∃j,j≤(i-1-a).toNat ∧ mismatch (run x j) (run y j) i := by
  apply Classical.byContradiction
  intro g
  apply u
  rw [show a=i-1-↑(i-1-a).toNat by omega]
  apply Center.recover
  intro j e
  exact ⟨Classical.byContradiction fun z => g ⟨j,e,Or.inl z⟩,
    Classical.byContradiction fun z => g ⟨j,e,Or.inr z⟩⟩

theorem no_beat (m i : Int) (t : Nat) : ¬beat (stock m) i t := by
  simp [beat,repeats,mismatch]

theorem no_gap (m i : Int) (t : Nat) : ¬gap (run (stock m) t) i := by
  have z : (fun j => stock m (j+(-120)))=stock m := by
    funext j
    rw [stock,stock,show (m-2-(j+-120))%120=(m-2-j)%120 by omega]
  have e := TrackOrigin.shifted (stock m) (-120) t
  rw [z] at e
  have f (j : Int) : run (stock m) t j=run (stock m) t (j-120) := congrFun e j
  exact fun g => g.elim (fun h => h (f i))
    (fun h => h (by rw [show i-121=i-1-120 by omega];exact f _))

theorem alarm (h : Held x m) (k : Nat) (l : m-3*↑k-121<i) :
    ∃t,11*k≤t ∧ t≤11*k+(i-m+3*↑k+120).toNat ∧ beat x i t := by
  have a := apart h k
  have u : run x (11*k) (m-3*↑k-121)≠run x (11*k+440) (m-3*↑k-121) :=
    fun z => Bool.false_ne_true (a.2.1.symm.trans (z.symm.trans a.1))
  obtain ⟨j,b,e⟩ := revealed u l
  rw [←run_add,←run_add,Nat.add_right_comm (11*k) 440] at e
  exact ⟨_,Nat.le_add_right ..,by omega,e⟩

/-- The same argument with a spatial translation gives a single-tick
detector, again with only four physical samples. -/
theorem spatial (h : Held x m) (k : Nat) (l : m-3*↑k-1<i) :
    ∃t,11*k≤t ∧ t≤11*k+(i-m+3*↑k).toNat ∧ gap (run x t) i := by
  obtain ⟨a,b⟩ := (arrive ..).mp (h.forever k).1
  let r := m-3*↑k-1
  have z : run x (11*k) r≠(fun j => run x (11*k) (j+(-120))) r := by
    dsimp [r]
    rw [b,a _ (by omega),stock,show
      (m-3*↑k-2-(m-3*↑k-1+-120))%120=119 by omega]
    decide +kernel
  obtain ⟨j,u,e⟩ := revealed (a:=r) (x:=run x (11*k)) (y:=fun j => run x (11*k) (j+(-120))) z l
  rw [TrackOrigin.shifted,←run_add] at e
  refine ⟨11*k+j,Nat.le_add_right ..,?_,?_⟩
  · unfold r at u;omega
  unfold mismatch at e
  exact e.imp_right fun f g => f (by dsimp only;rw [show i-1+-120=i-121 by omega];exact g)

theorem recurrent (h : Held x m) (i : Int) :
    frequent (beat x i) ∧ frequent (fun t => gap (run x t) i) := by
  constructor <;> intro M
  · obtain ⟨t,u,_,e⟩ := alarm h ((m-i).toNat+M) (i:=i) (by omega)
    exact ⟨t,by omega,e⟩
  obtain ⟨t,u,_,e⟩ := spatial h ((m-i).toNat+M) (i:=i) (by omega)
  exact ⟨t,by omega,e⟩

theorem late {s : Nat} (h : Held (run x s) m) (i : Int) :
    frequent (beat x i) ∧ frequent (fun t => gap (run x t) i) := by
  obtain ⟨a,b⟩ := recurrent h i
  constructor <;> intro M
  · obtain ⟨j,u,e⟩ := a M
    rw [beat,←run_add,←run_add,←Nat.add_assoc] at e
    exact ⟨_,by omega,e⟩
  obtain ⟨j,u,e⟩ := b M
  rw [←run_add] at e
  exact ⟨_,by omega,e⟩

end Rule30.DoubleRelay.Bobbin.Track.Post.Breach
