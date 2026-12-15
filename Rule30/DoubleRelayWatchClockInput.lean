import Rule30.DoubleRelayWatchClockRead

/-!
The second two-counter installation always loads the first program
state at the rightmost head. Its position carries Y. The encoder
folds the same two-row update once per unary token.
-/
namespace Rule30.Two.Feedback.Five.Watch.Clock

def start (w : List Bool) := input (field w) (parse w).1 (parse w).2 false

theorem speed (w : List Bool) : (field w).beat=1 := rfl
theorem fits (w : List Bool) :
    (parse w).1<2^(field w).width ∧ (parse w).2+1≤(field w).capacity :=
  ⟨Nat.lt_log2_self,Nat.le_refl _⟩

def encoder : Encoding where
  left := ⟨[true,false],by decide⟩
  right := ⟨[false],by decide⟩
  start w := (field w).left
  data w := List.ofFn fun i : Fin (field w).length =>
    start w ((field w).left+i.val)

private theorem leftRead (i : Nat) : encoder.left.read i=decide (i%2=0) := by
  have h : ∀ j : Fin 2, encoder.left.read j.val=decide (j.val=0) := by decide
  let j : Fin 2 := ⟨i%2,by omega⟩
  have e : encoder.left.read i=encoder.left.read j.val := by
    unfold Period.read
    congr 1
    exact Fin.ext (show i%2=(i%2)%2 by omega)
  rw [e,h]

private theorem rightRead (i : Nat) : encoder.right.read i=false := by
  have e : encoder.right.read i=encoder.right.read 0 := by
    unfold Period.read
    congr 1
    exact Fin.ext (show i%1=0%1 by omega)
  rw [e];rfl

theorem row (w : List Bool) : encoder.row w=start w := by
  have e : encoder.start w=(field w).left := rfl
  have a : (encoder.data w).length=(field w).length := by simp only [encoder,List.length_ofFn]
  funext j
  rw [Encoding.row]
  split
  · rename_i h
    rw [e] at h
    rw [leftRead,e,start,form _ _ _ (speed w),Layout.west _ (fits w).1 (fits w).2 _ h,Wall.stripe]
    simp only [show ((field w).left-j-1).toNat%2=0 ↔ j%2=1 by unfold Layout.left at *;omega]
  rename_i p
  rw [e] at p ⊢
  dsimp only
  split
  · simp only [encoder,List.get_eq_getElem,List.getElem_ofFn]
    rw [show (field w).left+↑(j-(field w).left).toNat=j by omega]
  rename_i r
  rw [rightRead,start,form _ _ _ (speed w),Layout.east _ _ _ _ (by rw [a] at r;omega)]

theorem install (w : List Bool) : sim.Rel (initial w) (encoder.row w) := by
  rw [row]
  exact init _ _ (speed w) (fits w).1 (fits w).2

theorem pair (a y : Nat) :
    let c := fast a y
    let x := encoder.row (word a y)
    x=input c a y false ∧ x (c.station-y-1)=false ∧ x (c.station-y)=true ∧
    (Halts (step code) (stopped code) (first a y) ↔ detector.eventually x) ∧
    (∀ t, detector.fires (run x t) ↔ t=c.date (y+1) ∧ y%2=0 ∧ a=0) := by
  have g := sim.correct (install (word a y))
  have h : encoder.row (word a y)=input (fast a y) a y false := by
    rw [row,start,field,parsed]
  rw [initial,parsed] at g
  have e := fields a y false (c:=fast a y) rfl
  refine ⟨h,?_,?_,g,?_⟩
  · rw [h];exact e.1
  · rw [h];exact e.2.1
  intro t
  rw [h]
  exact sourcePulse a y rfl Nat.lt_log2_self (Nat.le_refl _) t

theorem physical (a y : Nat) :
    let c := fast a y
    let x := encoder.row (word a y)
    let v := run x y
    let q := !(v (c.station-1))
    (∀ t, t≤y → (run x t c.station=true ↔ t=y)) ∧
    run x (y+1) c.station=q ∧
    run x (y+1+13*c.width) (c.station-9*↑c.width)=(q && decide (a=0)) ∧
    (∀ t, detector.fires (run x t) ↔
      t=c.date (y+1) ∧ run x (y+1+13*c.width) (c.station-9*↑c.width)=true) := by
  let c := fast a y
  have fit : a<2^c.width := Nat.lt_log2_self
  have s : c.beat=1 := rfl
  let x := encoder.row (word a y)
  have h : x=input c a y false := (pair a y).1
  have v : run x y=input c a 0 (Layout.flip false y) := by
    rw [h,reach _ _ _ s _ (Nat.le_refl _),Nat.sub_self]
  have l := (fields a 0 (Layout.flip false y) s).1
  rw [Int.natCast_zero,Int.sub_zero] at l
  have z : run x (y+1)=c.board a (!Layout.flip false y) 0 := by
    rw [run_add,v,arrival _ _ s]
  have b := Layout.writtenAt (q:=Layout.flip false (y+1)) fit (y+1)
  rw [duration s,← form _ _ _ s,← h] at b
  have d : run x (y+1) c.station=(!run x y (c.station-1)) := by
    rw [v,l,z]
    have w := c.bit a (!Layout.flip false y) 0
    rw [Layout.head,Layout.zero,Int.natCast_zero,Int.sub_zero] at w
    exact w
  refine ⟨?_,d,?_,?_⟩
  · intro t p
    change run x t c.station=true ↔ _
    rw [h,reach _ _ _ s _ p,(fields _ _ _ s).2.2.2]
    omega
  · rw [b.2,← d,b.1]
  intro t
  change detector.fires (run x t) ↔ t=c.date (y+1) ∧ run x _ _=true
  rw [b.2,h,form _ _ _ s,c.pulse _ fit (y+1) (Nat.le_refl _),Bool.and_eq_true,decide_eq_true_eq]

end Rule30.Two.Feedback.Five.Watch.Clock
