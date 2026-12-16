import Rule30.WatchHeadCanalUnisonPhasePad

/-! The two inputs can be chosen at the same width, with the
halting input further along the common moving orbit. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Unison
open Compass.Pulse (Word)
namespace Phase

def size (u : Word) := u.length+u.length+4

theorem monotone (u v w : Word) (l : u.length=v.length)
    (h : Queue.body (front v)≤Queue.body (front u)) :
    startAge (v++w)≤startAge (u++w) := by
  have e (a : Word) : (front a).length=5*a.length := by
    have g := ForwardLoom.Bobbin.Fifo.load.length a
    change (front a++[false]).length=5*a.length+1 at g
    rw [List.length_append,List.length_singleton] at g
    omega
  have f (a : Word) : input (a++w)=front a++input w := by
    simp [input,front,ForwardLoom.Bobbin.Fifo.load,List.flatMap_append]
  rw [startAge,startAge,Queue.formula,Queue.formula,Nat.pow_zero,Nat.one_mul,Nat.one_mul,
    f,f,Queue.append,Queue.append,e,e,l]
  omega

variable {n : Nat} (s : Nat → Fin n) (δ : Nat → Fin n → Bool → Fin n)

def classify (u : Word) := u.foldl (δ u.length) (s u.length)
def midway (u : Word) := u.foldl (δ (size u)) (s (size u))

theorem extend {u v : Word} (e : midway s δ u=midway s δ v) (l : u.length=v.length)
    (w : Word) (h : w.length=u.length+4) :
    classify s δ (u++w)=classify s δ (v++w) := by
  have p : (u++w).length=size u := by rw [List.length_append,h,size];omega
  have q : (v++w).length=size v := by rw [List.length_append,h,size,l];omega
  rw [classify,classify,p,q,List.foldl_append,List.foldl_append,←midway,←midway,e,
    show size u=size v by rw [size,size,l]]

structure Witness (m d : Nat) (u v : Word) : Prop where
  long : d≤u.length
  equal : u.length=v.length
  mode : classify s δ u=classify s δ v
  congruent : startAge u%m=startAge v%m
  order : startAge v≤startAge u
  halt : stops u
  live : ¬stops v

theorem choose {m d k i j : Nat} {g : 0<m} (a : i≤k) (b : i≠j)
    (l : (left d k i).length=(left d k j).length)
    (e : midway s δ (left d k i)=midway s δ (left d k j))
    (r : summary m g (left d k i)=summary m g (left d k j))
    (h : Queue.body (front (left d k j))≤Queue.body (front (left d k i))) :
    ∃u v,Witness s δ m d u v := by
  obtain ⟨p,_,_,q⟩ := lengths d k i a
  refine ⟨left d k i++right d k i,left d k j++right d k i,?_⟩
  exact ⟨by rw [List.length_append];omega,
    by rw [List.length_append,List.length_append,l],
    extend _ _ e l _ q,append r _,monotone _ _ _ l h,(test ..).mpr rfl,
    fun z => b ((test ..).mp z).symm⟩

theorem equalWidth (m d : Nat) (g : 0<m) : ∃u v,Witness s δ m d u v := by
  let k := n*(m*m)*5
  let f (i : Nat) : Fin k :=
    let u := left d k i
    join (join (midway s δ u) (summary m g u)) (⟨u.length%5,by omega⟩ : Fin 5)
  apply Classical.byContradiction
  intro no
  apply finitePigeon k f
  intro i a j b e
  obtain ⟨h,r⟩ := separate e
  obtain ⟨c,v⟩ := separate h
  have p := lengths d k i a
  have q := lengths d k j b
  have same : (left d k i).length=(left d k j).length := by
    have z : (left d k i).length%5=(left d k j).length%5 := congrArg Fin.val r
    dsimp only at p q
    omega
  by_cases l : i=j
  · exact l
  apply False.elim
  apply no
  rcases Nat.le_total (Queue.body (front (left d k j))) (Queue.body (front (left d k i))) with o|o
  · exact choose s δ a l same c v o
  exact choose s δ b (Ne.symm l) same.symm c.symm v.symm o

end Phase
end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Unison
