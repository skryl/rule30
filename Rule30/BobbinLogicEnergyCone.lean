import Rule30.BobbinLogicEnergy

/-! Every finite word has a finite descendant after which every
continuation is just the same coordinatewise translation. This
does not assume bounded word growth on the other branches. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Energy
open Branch (sec jump)
open Action (act below)
set_option Elab.async false

theorem sum.add (f g : Digit → Nat) :
    sum (fun i => f i+g i)=sum f+sum g := by
  simp only [sum]
  omega

theorem sum.move (f : Digit → Nat) (r : Digit) :
    sum (fun i => f (next i r))=sum f := by
  by_cases p : r=3
  · subst r
    change f 1+f 2+f 3+f 4+f 0=f 0+f 1+f 2+f 3+f 4
    omega
  simp only [next,if_neg p]

theorem total (w : Tape) : sum (fun i => threes (sec w i))=mass w := by
  induction w with
  | nil => rfl
  | cons r w ih =>
    have a (d : Digit) : sum (fun i => threes (put i d))=(put 0 d).length := by
      decide +revert +kernel
    simp only [first,threes.join,sum.add]
    rw [a,sum.move (fun i => threes (sec w i)) r,ih,mass]

def Stable (w : Tape) := ∀s,mass w≤mass (below w s)

theorem minimum (w : Tape) : ∃p,Stable (below w p) := by
  generalize e : mass w=k
  induction k using Nat.strongRecOn generalizing w with
  | ind k ih =>
    by_cases h : Stable w
    · exact ⟨[],h⟩
    have g : ∃u,mass (below w u)<mass w := by
      apply Classical.byContradiction
      intro z
      exact h (fun u => Nat.le_of_not_lt (fun p => z ⟨u,p⟩))
    obtain ⟨u,l⟩ := g
    obtain ⟨v,a⟩ := ih (mass (below w u)) (by omega) _ rfl
    exact ⟨u++v,by rw [Action.below.append];exact a⟩

variable {w : Tape}

theorem Stable.uniform (h : Stable w) (i : Digit) :
    threes (sec w i)=threes (sec w 0) := flat (fun i => h [i]) i

theorem Stable.massEq (h : Stable w) (i : Digit) : mass (sec w i)=mass w := by
  have a := balance w i
  rw [h.uniform i,h.uniform (i-1)] at a
  omega

theorem Stable.count (h : Stable w) (i : Digit) :
    5*threes (sec w i)=mass w := by
  have a := total w
  simp only [sum,h.uniform] at a
  rw [h.uniform i]
  omega

theorem Stable.child (h : Stable w) (i : Digit) : Stable (sec w i) := by
  intro s
  rw [h.massEq]
  exact h (i::s)

theorem Stable.belowEq (h : Stable w) (s : Tape) :
    Stable (below w s) ∧ mass (below w s)=mass w := by
  induction s generalizing w with
  | nil => exact ⟨h,rfl⟩
  | cons i s ih =>
    obtain ⟨p,e⟩ := ih (h.child i)
    exact ⟨p,e.trans (h.massEq i)⟩

theorem Stable.translate (h : Stable w) (i : Digit) (s : Tape) :
    act (sec w i) s=s.map (fun j => j+phase (mass w/5)) := by
  induction s generalizing w i with
  | nil => rfl
  | cons j s ih =>
    rw [act,Affine.endAt,List.map_cons]
    change (j+jump (sec w i))::act (sec (sec w i) j) s=_
    have g : threes (sec w i)=mass w/5 := by have a := h.count i;omega
    rw [←threes.cursor,g,ih (h.child i) j,h.massEq]

theorem Stable.width (h : Stable w) (i : Digit) (s : Tape) :
    (below (sec w i) s).length=mass w := by
  induction s generalizing w i with
  | nil => exact mass.length _ _
  | cons r s ih =>
    exact (ih (h.child i) r).trans (h.massEq i)

/-- A whole infinite cone with no conditional cursor response.
One prefix works for every length and every continuation. -/
theorem cone (w : Tape) :
    ∃p : Tape, ∃k : Nat, ∀s : Tape,
      act (below w p) s=s.map (fun j => j+phase k) ∧
      (below w (p++s)).length=5*k := by
  obtain ⟨u,h⟩ := minimum w
  refine ⟨u++[0],mass (below w u)/5,?_⟩
  intro s
  simp only [Action.below.append]
  refine ⟨h.translate 0 s,?_⟩
  have e := h.count 0
  have d : 5*(mass (below w u)/5)=mass (below w u) := by omega
  rw [d]
  exact h.width 0 s

end Rule30.ForwardLoom.Bobbin.Fifo.Energy
