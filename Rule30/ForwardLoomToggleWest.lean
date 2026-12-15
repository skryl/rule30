import Rule30.ForwardLoomToggleCatch

/-! One western command replaces the two ones at sites six and
seven by zeros at a prescribed tick. Its entire input depends only
on the distance. Preimages are computed on the pure period. -/
namespace Rule30.ForwardLoom.Toggle
open Rotor.Front.Pair.Compass.Queue.Flare
open Quick.Seven.Library.Steer.Back (predecessor forward)

def plain (d : Nat) : Row := fun i => bit (116-39*↑d+i)
def ray (d : Nat) : Int := 7-↑d

/-- All western preparation uses the undisturbed period, independently
of the eastern signal and its entire later history. -/
def west : Nat → Row
  | 0 => fun i => if i=6 ∨ i=7 then false else plain 0 i
  | d+1 => predecessor (plain (d+1)) (west d) (ray d)

def join (x : Row) (d : Nat) : Row := fun i =>
  if i≤ray d then west d i else x i

def Clear (x : Row) (d : Nat) := ∀ i≤(8:Int), x i=plain d i

theorem rotate (d : Nat) : step (plain (d+1))=plain d := by
  funext i
  rw [step,plain,plain,plain,plain,
    show 116-39*↑(d+1:Nat)+(i-1)=116-39*↑(d+1:Nat)+i-1 by omega,
    show 116-39*↑(d+1:Nat)+(i+1)=116-39*↑(d+1:Nat)+i+1 by omega,
    tick,show 116-39*↑(d+1:Nat)+i+39=116-39*↑d+i by omega]

theorem common (d : Nat) (i : Int) (h : ray d<i) : west d i=plain d i := by
  cases d with
  | zero => simp only [west];rw [if_neg (by dsimp [ray] at h;omega)]
  | succ d => rw [west,predecessor,if_pos (by dsimp [ray] at *;omega)]

theorem tickWest (d : Nat) : step (west (d+1))=west d := by
  rw [west]
  apply forward
  rw [rotate]
  exact common d

theorem lead (d : Nat) : west d (ray d)≠plain d (ray d) := by
  induction d with
  | zero => decide
  | succ d ih =>
    intro e
    apply ih
    rw [←tickWest,←rotate d,step,step,show ray d-1=ray (d+1) by dsimp [ray];omega,
      e,common _ _ (by dsimp [ray];omega),common _ _ (by dsimp [ray];omega)]

theorem reaches (d : Nat) : run (west d) d=west 0 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [Nat.add_comm,run_add,Nat.add_comm 1 d]
    change run (step (west (d+1))) d=_
    rw [tickWest,ih]

theorem below (d : Nat) (i : Int) (h : i<6-32*↑d) : west d i=plain d i := by
  have a : Base (run (west d) d) 6 122 := by
    rw [reaches]
    intro j hj
    simp only [west];rw [if_neg (by omega),plain]
    apply same
    omega
  rw [Back.past a i h,plain]
  apply same
  omega

private theorem finalTicks : ∀ k : Fin 10,
    ¬(west k.val (-2)=false ∧ west k.val (-1)=false ∧
      west k.val 0=true ∧ west k.val 1=true) := by
  decide +kernel

theorem quiet (d : Nat) : ¬lit (west d) := by
  by_cases h : d<10
  · exact finalTicks ⟨d,h⟩
  have a : Base (plain d) 14 (130-39*↑d) := by
    intro i _
    rw [plain]
    apply same
    omega
  intro f
  apply a.quiet (by omega) (by omega)
  rw [lit,←common d (-2) (by dsimp [ray];omega),←common d (-1) (by dsimp [ray];omega),
    ←common d 0 (by dsimp [ray];omega),←common d 1 (by dsimp [ray];omega)]
  exact f

variable {x : Row} {d t : Nat}

theorem Clear.western (h : Clear x d) (i : Int) (b : i≤8) :
    join x d i=west d i := by
  rw [join]
  split
  · rfl
  rename_i e
  rw [h i b,common _ _ (by omega)]

theorem Clear.dark (h : Clear x d) : ¬lit (join x d) := by
  rw [lit,h.western _ (by omega),h.western _ (by omega),
    h.western _ (by omega),h.western _ (by omega)]
  exact quiet d

theorem Clear.next (h : Clear x (d+1)) : step (join x (d+1))=join (step x) d := by
  funext i
  change _=if i≤ray d then west d i else step x i
  split
  · rename_i hi
    dsimp [ray] at hi
    rw [←tickWest,step,step,h.western _ (by omega),h.western _ (by omega),
      h.western _ (by omega)]
  rename_i hi
  rw [step,step,join,join,join,if_neg (by dsimp [ray] at *;omega),
    if_neg (by dsimp [ray] at *;omega),if_neg (by dsimp [ray] at *;omega)]

theorem countdown (b : t≤d) (h : ∀ s<t, Clear (run x s) (d-s)) :
    run (join x d) t=join (run x t) (d-t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have a := h t (by omega)
    rw [show d-t=d-(t+1)+1 by omega] at a
    rw [run,ih (by omega) (fun s hs => h s (by omega)),
      show d-t=d-(t+1)+1 by omega,a.next]
    rfl

theorem above (x : Row) (d t : Nat) (i : Int) (b : ray d+↑t<i) :
    run (join x d) t i=run x t i := by
  apply light_cone
  intro j lo _
  rw [join,if_neg (by omega)]

theorem early (h : first x t) (e : t+10≤d) : first (join x d) t := by
  have a (s : Nat) (b : s≤t) : lit (run (join x d) s) ↔ lit (run x s) := by
    rw [lit,lit,above _ _ _ (-2) (by dsimp [ray];omega),above _ _ _ (-1) (by dsimp [ray];omega),
      above _ _ _ 0 (by dsimp [ray];omega),above _ _ _ 1 (by dsimp [ray];omega)]
  exact ⟨(a _ (by omega)).mpr h.1,fun s hs f => h.2 s hs ((a s (by omega)).mp f)⟩

end Rule30.ForwardLoom.Toggle
