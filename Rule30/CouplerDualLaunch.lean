import Rule30.CouplerDual

/-! A single arbitrary ternary word on the far side of a triangle
compiles to an ordinary binary patch. The proof checks the western
edge, all the internal cells and the copied trace. -/
namespace Rule30.Coupler.Wicket.Dual
open Rotor.Front.Pair.Compass.Queue.Flare
open Center.Reverse (word short crop)
open Center (word_bit)
set_option maxRecDepth 8192
set_option maxHeartbeats 460000
set_option Elab.async false

variable {x : Row} {a : Int} {t n m k : Nat}

variable {s : Tape}

def seed (a : Int) (n : Nat) (s : Tape) : Row := fun i =>
  if i<a then bit (2+(i-a)) else
  if i≤a+↑n then cell (layers s (a+↑n-i).toNat 0) else false

theorem base (a : Int) (n : Nat) (s : Tape) : Base (seed a n s) a 2 :=
  fun _ l => if_pos l

theorem patch (a : Int) (n : Nat) (s : Tape) : ∀i>a+↑n,seed a n s i=false := by
  intro i l
  rw [seed,if_neg (by omega),if_neg (by omega)]

theorem adjacent (s : Tape) (t : Nat) (k : Nat) (l : 0<k) :
    letter (cell (layers s k t)) (cell (layers s (k-1) t))=layers s k t ∧
    localRule (cell (layers s (k+1) t)) (cell (layers s k t))
      (cell (layers s (k-1) t))=cell (layers s k (t+1)) := by
  cases k with
  | zero => omega
  | succ k =>
    exact ⟨laws.1 _ _,laws.2 _ _ _⟩

theorem march (h : Triangle n s) (a : Int) (e : t<n) :
    Base (run (seed a n s) t) a (2+39*↑t) ∧
    ∀k,t≤k → k≤n → run (seed a n s) t (a+↑n-↑k)=cell (layers s k t) := by
  induction t with
  | zero =>
    refine ⟨base a n s,?_⟩
    intro k _ l
    rw [run,seed,if_neg (by omega),if_pos (by omega),
      show (a+↑n-(a+↑n-↑k)).toNat=k by omega]
  | succ t ih =>
    obtain ⟨f,g⟩ := ih (by omega)
    have w := g n (by omega) (by omega)
    rw [Int.add_sub_cancel,h _ (by omega)] at w
    constructor
    · have v := f.next (d:=false) (.inr (w ▸ (rim t).1))
      rwa [show back false=0 from rfl,Int.sub_zero,Int.sub_zero,
        show 2+39*↑t+39=(2:Int)+39*↑(t+1:Nat) by omega] at v
    intro k u l
    have z : run (seed a n s) t (a+↑n-↑k-1)=cell (layers s (k+1) t) := by
      by_cases d : k=n
      · subst k
        rw [Int.add_sub_cancel,f _ (by omega),show 2+39*↑t+(a-1-a)=2+39*↑t-1 by omega,
          layers,pass,h _ (by omega),h _ e,(rim t).2]
      rw [show a+↑n-↑k-1=a+↑n-↑(k+1:Nat) by omega,g _ (by omega) (by omega)]
    rw [run,step,z,g _ (by omega) l,
      show a+↑n-↑k+1=a+↑n-↑(k-1:Nat) by omega,g _ (by omega) (by omega)]
    exact (adjacent s t k (by omega)).2

theorem printed (h : Triangle n s) (a : Int) (e : t<n) :
    trace (seed a n s) a t=target t := by
  have f := (march h a e).2
  have u := f n (by omega) (by omega)
  have v := f (n-1) (by omega) (by omega)
  rw [Int.add_sub_cancel] at u
  rw [show a+↑n-↑(n-1:Nat)=a+1 by omega] at v
  rw [trace,u,v,(adjacent s t n (by omega)).1,h t e]

end Rule30.Coupler.Wicket.Dual
