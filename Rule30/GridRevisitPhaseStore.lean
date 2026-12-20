import Rule30.GridRevisitPhaseBank

/-!
The unbounded counter and the period-34 dot product run together.
For N pairs, the pulse reaches a finite western array at count
A+130N−dot. Its full record distinguishes all such counts.
The installer uses A and the length alone to size and preload
the receiver. Both exterior tails are blank.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Bank
open HiddenTile HiddenFollow.Phase
open Ruler (frame)

abbrev Inputs := List (Bool × Bool)

def lower (a n : Nat) : Int := -68*(↑a+130*↑n+1)
def initial (a n : Nat) : Row := fun i =>
  if lower a n≤i ∧ i<0 then reference (34*a+78*n) i else false

def source (n : Nat) : Int := 5736*↑n
def row (a : Nat) (u : Inputs) := load (initial a u.length) (source u.length) u

def Holds (x : Row) (l : Int) (s : Nat) := ∀i,l≤i → i<0 → x i=reference s i

variable {x : Row} {l : Int} {t s p : Nat}

theorem border (h : Border x 0 p) (e : (18+s)%34=p%34) :
    x 0=reference s 0 ∧
    (x 0 || x 1)=(reference s 0 || reference s 1) := by
  obtain ⟨q,r,z⟩ := h.small
  have u := r 0 (by decide)
  have v := r 1 (by decide)
  rw [Int.natCast_zero,Int.add_zero] at u
  rw [Int.natCast_one,Int.zero_add] at v
  have d : pair (18+s)=eff q.val := by rw [z,pair,pair,e]
  rw [east _ _ (by decide),east _ 1 (by decide),u,v,edgeBits,edgeBits,d]
  exact (by decide : ∀q : Fin 4,
    q.val.testBit 0=(eff q.val).testBit 0 ∧ (q.val.testBit 0 || q.val.testBit 1)=
      ((eff q.val).testBit 0 || (eff q.val).testBit 1)) q

theorem Holds.progress (h : Holds x l s) (e : (18+s)%34=p%34)
    (g : ∀k,k<t → Border (frame x k) 0 (p+k)) : Holds (frame x t) l (s+t) := by
  induction t with
  | zero => rw [Ruler.origin,Nat.add_zero];exact h
  | succ t ih =>
    have b := ih (fun k q => g k (by omega))
    have u := border (s:=s+t) (g t (by omega)) (by omega)
    intro i a z
    rw [←Nat.add_assoc,HiddenTile.advance,next _ _ z,b _ a z]
    rcases show i= -1 ∨ i= -2 ∨ i< -2 by omega with rfl|rfl|w
    · rw [show (-1:Int)+1=0 by decide,show (-1:Int)+2=1 by decide,localRule,localRule,u.2]
    · rw [b _ (by omega) (by omega),show (-2:Int)+2=0 by decide,u.1]
    rw [b _ (by omega) (by omega),b _ (by omega) (by omega)]

theorem finite (a : Nat) (u : Inputs) (i : Int)
    (g : i<lower a u.length ∨ source u.length+20≤i) : row a u i=false := by
  rcases g with q|q
  · rw [row,HiddenFollow.Phase.west _ _ _ _ (by unfold source;unfold lower at q;omega),
      initial,if_neg (by omega)]
  rw [row,HiddenFollow.Phase.east _ _ _ _ q,initial,if_neg (by unfold source at q;omega)]

theorem loaded (a : Nat) (u : Inputs) :
    Holds (row a u) (lower a u.length) (34*a+78*u.length) := by
  intro i q z
  rw [row,HiddenFollow.Phase.west _ _ _ _ (by unfold source;omega),initial,if_pos ⟨q,z⟩]

def duration (u : Inputs) := 4342*u.length-34*dot u
def sum (a : Nat) (u : Inputs) := a+130*u.length-dot u

theorem program (a : Nat) (u : Inputs) :
    duration u+34*dot u=4342*u.length ∧
    (∀r,r<duration u → Border (frame (row a u) r) 0 (18+78*u.length+r)) ∧
    State.low.On (frame (row a u) (duration u)) 0 := by
  obtain ⟨t,e,g,b⟩ := (HiddenFollow.Phase.loaded (initial a u.length) (source u.length) u).product
  rw [show source u.length-5736*↑u.length=0 by unfold source;omega] at g b
  rw [show duration u=t by unfold duration;omega]
  exact ⟨e,g,b⟩

theorem during (a : Nat) (u : Inputs) (b : t≤duration u) :
    Holds (frame (row a u) t) (lower a u.length) (34*a+78*u.length+t) :=
  (loaded a u).progress (p:=18+78*u.length) (by omega)
    (fun k l => (program a u).2.1 k (by omega))

theorem contact (a : Nat) (u : Inputs) :
    let z := frame (row a u) (duration u)
    State.low.On z 0 ∧
    ∀i,lower a u.length≤i → i<0 → z i=phase (sum a u) i := by
  obtain ⟨e,_,q⟩ := program a u
  have g := during a u (Nat.le_refl _)
  rw [show 34*a+78*u.length+duration u=34*sum a u by unfold sum;omega] at g
  exact ⟨q,g⟩

theorem differentCount (a : Nat) (u v : Inputs) (q : u.length=v.length) (l : dot u<dot v) :
    ∃i,lower a u.length≤i ∧ i<0 ∧
      frame (row a u) (duration u) i≠frame (row a v) (duration v) i := by
  have e := (program a v).1
  have f : sum a v<sum a u := by unfold sum;omega
  let i : Int := -2*↑(34*sum a u:Nat)
  have b : lower a u.length≤i := by unfold lower i sum;omega
  have c : i<0 := by unfold i;omega
  refine ⟨i,b,c,?_⟩
  rw [(contact a u).2 _ b c,(contact a v).2 _ (q ▸ b) c,phase,phase,
      (leading (34*sum a u)).1,(leading (34*sum a v)).2 _ (by omega)]
  decide

end Rule30.Grid.Revisit.PhaseCounter.Bank
