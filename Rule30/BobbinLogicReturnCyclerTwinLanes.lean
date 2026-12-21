import Rule30.BobbinLogicReturnCyclerTwinShort

/-! For a three-sweep divider, the first sweep produces five
translated copies of a word. Run the remaining two sweeps on these
copies in parallel. One vertex records five pairs of phases. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Duo.Cut.Lanes
open Action (act below)
open Energy (mass)
open Normal (move)
set_option Elab.async false

abbrev Lane := Digit × Digit
abbrev Board := Digit → Lane

def row (s : Lane) : Tape := [s.1,s.2]
def run (s : Lane) (w : Tape) : Lane :=
  ((send s.1 w).write,(send s.2 (send s.1 w).ones).write)

theorem runEq (s : Lane) (w : Tape) : act w (row s)=row (run s w) := rfl

theorem rowInj {s t : Lane} (h : row s=row t) : s=t := by
  simp only [row,List.cons.injEq] at h
  exact Prod.ext h.1 h.2.1

theorem runJoin (s : Lane) (x y : Tape) : run s (x++y)=run (run s x) y := by
  apply rowInj
  rw [←runEq,Action.append,runEq s,runEq]

def total (f : Digit → Nat) : Nat := f 0 + f 1 + f 2 + f 3 + f 4

def turn (b : Board) (d : Digit) : Board := fun i => b (i+d)

def follow (b : Board) (x : Tape) : Board := fun i => run (b i) (move i x)

def cost (b : Board) (x : Tape) : Nat :=
  total fun i => mass (below (move i x) (row (b i)))

theorem followEmpty (b : Board) : follow b []=b := by
  funext i
  rfl

theorem followJoin (b : Board) (x y : Tape) :
    follow b (x++y)=follow (follow b x) y := by
  funext i
  simp only [follow,move,List.map_append,runJoin]

theorem costEmpty (b : Board) : cost b []=0 := rfl

theorem costJoin (b : Board) (x y : Tape) :
    cost b (x++y)=cost b x+cost (follow b x) y := by
  simp only [cost,total,move,List.map_append,Action.below.product,mass.join,runEq,follow]
  omega

theorem cover : ∀d i : Digit,d≠0 →
    i=0 ∨ i=d ∨ i=d+d ∨ i=d+(d+d) ∨ i=d+(d+(d+d)) := by decide

theorem casesShift : ∀d : Digit,d≠0 → d=1 ∨ d=2 ∨ d=3 ∨ d=4 := by decide

theorem subtotal (f : Digit → Nat) (d : Digit) (e : d≠0) :
    total f=f 0+f d+f (d+d)+f (d+(d+d))+f (d+(d+(d+d))) := by
  rcases casesShift d e with rfl|rfl|rfl|rfl
  · rfl
  · change total f=f 0+f 2+f 4+f 1+f 3
    unfold total
    omega
  · change total f=f 0+f 3+f 1+f 4+f 2
    unfold total
    omega
  · change total f=f 0+f 4+f 3+f 2+f 1
    unfold total
    omega

def pack (d : Digit) (a b c f g : Lane) : Board :=
  fun i => if i=0 then a else if i=d then b else if i=d+d then c
    else if i=d+(d+d) then f else g

theorem unpack (d : Digit) (e : d≠0) (a b c f g : Lane) :
    let k := pack d a b c f g
    k 0=a ∧ k d=b ∧ k (d+d)=c ∧ k (d+(d+d))=f ∧ k (d+(d+(d+d)))=g := by
  rcases casesShift d e with rfl|rfl|rfl|rfl <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem rollsEq (d : Digit) (x : Tape) :
    rolls d x 5=move 0 x++(move d x++(move (d+d) x++
      (move (d+(d+d)) x++move (d+(d+(d+d))) x))) := by
  have a (i j : Digit) (w : Tape) : move i (move j w)=move (i+j) w := by
    induction w with
    | nil => rfl
    | cons k w ih =>
      simp only [move,List.map_cons] at ih ⊢
      rw [(show ∀i j k : Digit,i+(j+k)=i+j+k by decide),ih]
  have z : move 0 x=x := by
    induction x with
    | nil => rfl
    | cons k w ih =>
      simp only [move,List.map_cons] at ih ⊢
      rw [(show ∀i : Digit,0+i=i by decide),ih]
  have j (i : Digit) (w v : Tape) : move i (w++v)=move i w++move i v :=
    List.map_append
  have k (i : Digit) : move i []=[] := rfl
  rw [z]
  simp only [rolls,k,List.append_nil,j,a]

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Duo.Cut.Lanes
