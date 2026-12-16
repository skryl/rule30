import Rule30.PentaPostRaw

/-! For a continuously armed finite-state detector, any firing
after some prefix can be moved to a short extension of that same
prefix. Unlike the clocked Meter, this detector has no external
counter. It can be chosen separately for each input length. -/
namespace Rule30.Penta.Post.Literal
set_option Elab.async false

structure Bell (m : Nat) where
  init : Fin m
  move : Fin m → Bool → Fin m
  ring : Fin m → Bool → Bool

namespace Bell
variable {m : Nat} (b : Bell m) {p q : Signal} {i j d : Nat}

def state (p : Signal) : Nat → Fin m
  | 0 => b.init
  | d+1 => b.move (state p d) (p d)

def event (p : Signal) (d : Nat) := b.ring (b.state p d) (p d)
def Fired (p : Signal) := ∃d,b.event p d=true

theorem agree (h : ∀i<d,p i=q i) : b.state p d=b.state q d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [state,state,ih (fun i l => h i (by omega)),h _ (by omega)]

theorem same (h : ∀i≤d,p i=q i) : b.event p d=b.event q d := by
  rw [event,event,b.agree (fun i l => h i (by omega)),h _ (Nat.le_refl d)]

def join (p : Signal) (i j : Nat) : Signal :=
  fun t => if t<i then p t else p (j+(t-i))

theorem joined (p : Signal) (i j t : Nat) : join p i j (i+t)=p (j+t) := by
  rw [join,if_neg (by omega),Nat.add_sub_cancel_left]

theorem shorter (h : b.state p i=b.state p j) (t : Nat) :
    b.event (join p i j) (i+t)=b.event p (j+t) := by
  have g : b.state (join p i j) (i+t)=b.state p (j+t) := by
    induction t with
    | zero => exact (b.agree (d:=i) (p:=join p i j) (q:=p) (fun _ e => if_pos e)).trans h
    | succ t ih => rw [←Nat.add_assoc,←Nat.add_assoc,state,state,joined,ih]
  rw [event,event,g,joined]

theorem compact (D : Nat) (h : b.event p d=true) :
    ∃q t, (∀i<D,p i=q i) ∧ t<D+m ∧ b.event q t=true := by
  induction d using Nat.strongRecOn generalizing p with
  | ind d ih =>
    by_cases e : d<D+m
    · exact ⟨p,d,fun _ _ => rfl,e,h⟩
    obtain ⟨i,j,s,t,u⟩ := Cascade.duplicate m (fun i => (b.state p (D+i)).val)
      (fun i => (b.state p (D+i)).isLt)
    let k := d-(D+j)
    have v := b.shorter (Fin.ext u) k
    rw [show D+j+k=d by unfold k;omega,h] at v
    obtain ⟨q,n,a,l,f⟩ := ih _ (by unfold k;omega) v
    exact ⟨q,n,fun i' g => Eq.trans (Eq.symm (if_pos (by omega : i'<D+i))) (a i' g),l,f⟩

def sounds (c : CTS.Program) (w : List Bool) := b.Fired (trace (seed c w))

end Bell
end Rule30.Penta.Post.Literal
