import Rule30.RingChoiceGuard

/-!
An isolated literal high prints the selected word. Moving the high
within its own address field changes the printout independently of
earlier fields. A blank interval of any multiple of the period retains
the word. All words use the same schedule.
-/
namespace Rule30.RingChoice
open RingScan
set_option Elab.async false
set_option maxHeartbeats 3500000

theorem Reset.skip {x : Tape} {a n : Nat} (h : Reset x a n)
    (z : ∀ i<n, passes x i a=false) : Reset x (a+1) n := by
  intro i l
  rw [state,h i l,z i l]
  rfl

theorem Reset.zeros {x : Tape} {a n r : Nat} (h : Reset x a n)
    (z : ∀ i<r,x (a+i)=false) : Reset x (a+r) n := by
  induction r with
  | zero => exact h
  | succ r ih =>
    have p := ih (fun i l => z i (by omega))
    apply p.skip
    intro i l
    have e : band x dark a 0 (r+1) := fun j u => z j u
    have f := isolated h (origin dark n) e i (by omega) r (by omega)
    have q : passes dark i=dark := by
      conv => lhs;arg 1;rw [←dark_fixed i]
      exact reverse_cancel dark i
    rw [f,q]
    rfl

noncomputable section
def level (k : Nat) := single.stage (12*k)+3
abbrev Address (k : Nat) := Fin (2^(12*k))

def head (k : Nat) := fence (level k)+stride (12*k)
def stamp {k : Nat} (u : Address k) := head k-3*u.val

theorem legal {k : Nat} (u : Address k) :
    fence (level k)≤stamp u ∧ stamp u+3*u.val=head k := by
  have := u.isLt
  unfold stamp head stride
  omega

def Mark {k : Nat} (x : Tape) (a : Nat) (u : Address k) (stop : Nat) :=
  Guarded x a (level k) ∧
  ∀ i, a+fence (level k)≤i → i≤stop → x i=decide (i=a+stamp u)

theorem Mark.rest {k : Nat} {x : Tape} {a : Nat} {u : Address k} {t : Nat}
    (h : Mark x a u t) (l : a+stamp u≤t) : Reset x (a+stamp u) (level k) := by
  have p := (legal u).1
  have e := h.1.reset.zeros (r:=stamp u-fence (level k)) (by
    intro j m
    rw [h.2 _ (by omega) (by omega),decide_eq_false (by omega)])
  rwa [show a+fence (level k)+(stamp u-fence (level k))=a+stamp u by omega] at e

namespace Port
variable {k : Nat} (g : Port single k)

def out (a r : Nat) := a+head k+g.location r

theorem physical {x : Tape} {a r d j : Nat} {u : Address k}
    (p : Mark x a u (g.out a r)) (l : g.out a r<d) (e : level k≤d)
    (v : j∈g.stages) :
    signal (row x) (g.out a r) (date d (lag (s:=single) j))=probe single g.site u.val j := by
  have b : 2+(single.stage j+1)≤level k := by
    have := early single (Nat.le_of_lt (g.limit v))
    unfold level
    omega
  have h := (legal u).2
  have c : g.out a r=a+stamp u+(g.site+3*u.val+stride (12*k)*r) := by
    unfold out location
    omega
  let i := g.site+3*u.val+stride (12*k)*r
  have f : band x spike (a+stamp u) 0 (i+1) := by
    intro m z
    have t := (legal u).1
    unfold i at z
    rw [p.2 _ (by omega) (by omega),spike]
    exact decide_eq_decide.mpr (by omega)
  have w := isolated (p.rest (by omega)) (origin spike _) f _ b i (by omega)
  have y := observe x d (lag (s:=single) j) (g.out a r) (Nat.le_trans b e) l
  rw [atTime,Cascade.frame,Int.zero_add] at y
  unfold i at w
  rw [Nat.zero_add,←c] at w
  rw [signal,y,lag,w]
  exact (period single g.site _ j g.enough (g.limit v)).multiple r _ (by omega)

def message (u : Address k) := (g.stages.map (probe single g.site u.val)).reverse

theorem decode {x : Tape} {a r d : Nat} {u : Address k}
    (p : Mark x a u (g.out a r)) (l : g.out a r<d) (e : level k≤d) :
    (g.schedule d).map (signal (row x) (g.out a r))=g.message u := by
  rw [schedule,List.map_map,List.map_reverse,message]
  apply congrArg List.reverse
  exact List.map_congr_left (fun j h => g.physical p l e h)

theorem represent (w : Word) (l : w.length=k) : ∃ u : Address k,g.message u=w := by
  obtain ⟨i,h,z⟩ := g.covers w.reverse (by simp [l,g.width])
  exact ⟨⟨i,h⟩,(congrArg List.reverse z).trans (List.reverse_reverse _)⟩

end Port
end
end Rule30.RingChoice
