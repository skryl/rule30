import Rule30.ForwardLoomSeamWall

/-! The band can follow a bounded cycling head, provided its
width covers the excursion. With one fixed sampled cell the
general agreement implication is already false. -/
namespace Rule30.ForwardLoom.Strip

def Cycling (x : Row) (a : Int) (span d n p c : Nat) :=
  ∀j≤n,∃k : Int,a≤k ∧ k≤a+↑span ∧
    ∀i,k≤i → i<k+↑span+2*↑d → run x (j*d+p) (i+c)=run x (j*d) i

theorem Cycling.inner {x : Row} {a : Int} {span d n p c : Nat}
    (h : Cycling x a span d n p c) :
    Stock x (a+↑span) d n p c := by
  intro j l i e f
  obtain ⟨k,u,v,z⟩ := h _ l
  exact z _ (by omega) (by omega)

def background : Row := fun _ => false
def alternate : Row := fun i => decide (i%2=1)

theorem constant (n : Nat) : run background n=background := by
  induction n with
  | zero => rfl
  | succ n ih => rw [run,ih];rfl

theorem fixed (n : Nat) : run alternate n=alternate := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [run,ih]
    funext i
    simp only [step,alternate]
    rcases show i%2=0 ∨ i%2=1 by omega with a|a
    · rw [a,show (i-1)%2=1 by omega,show (i+1)%2=1 by omega];rfl
    rw [a,show (i-1)%2=0 by omega,show (i+1)%2=0 by omega];rfl

theorem single_column :
    (∀t,run background t 0=run alternate t 0) ∧
      background (-1)≠alternate (-1) := by
  constructor
  · intro t;rw [constant,fixed];rfl
  decide

open Seam

theorem example17 :
    let x := run (seed (laterInput 2 3 1)) 65
    let y := changeOne x
    Clear x 97 ∧ Clear y 97 ∧
      run x 55 2=true ∧ run y 55 2=false ∧
      ¬(Stock x 14 20 4 17 17 ∧ Stock y 14 20 4 17 17) := by
  have a := finite_window (k:=2) (j:=0) (r:=1) (m:=3) (l:=1)
    (d:=20) (n:=4) (p:=17) (c:=17) (a:=14)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have b := opposite (k:=2) (j:=0) (r:=1) (m:=3) (l:=1) (by decide)
  exact ⟨a.1,a.2.1,b.1,b.2,a.2.2⟩

theorem any_p {p c d : Nat} {a : Int} (g : 0<d) (v : 0<c)
    (u : c≤p) (h : 2≤a) (k l j : Nat) :
    ∃m n : Nat,
      let x := run (seed (laterInput k m l)) (contact k j)
      j≤m ∧ Clear x (n*d+p) ∧ Clear (changeOne x) (n*d+p) ∧
        ¬(Stock x a d n p c ∧ Stock (changeOne x) a d n p c) := by
  let r := (p+1)*p
  let n := a.toNat+40*r+15
  let m := j+r+n*d+p
  have e : j+r≤m := by unfold m;omega
  have f : n≤n*d := by have := Nat.mul_le_mul_left n g;omega
  have t : a+↑(40*r+15:Nat)≤↑(n*d:Nat) := by
    have b : a+↑(40*r+15:Nat)=↑n := by unfold n;omega
    omega
  have z := eventual p c (40*r+15) v u (by change r≤_;omega)
  exact ⟨m,n,by omega,finite_window e g u h t z (by unfold m;omega)⟩

end Rule30.ForwardLoom.Strip
