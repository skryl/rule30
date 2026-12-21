import Rule30.GridRevisitMajorityHigherTripleOriginal
import Rule30.Front
import Rule30.Locality

/-!
The failed bit lies on exactly the ray of the original tested memory
cell. At the stationary receiver the time of first sensitivity is
independent of the launch time. Following this ray does not require
any claim about the value of the intervening eastern cells.
-/
namespace Rule30.Grid.Revisit.Majority.Higher.Triple
set_option Elab.async false

structure Arrival (x : Row) (t : Nat) (p : Int) (b : Bool) (u : Nat) : Prop where
  ready : t≤u
  coordinate : p=↑t-↑u
  active : run x t p=(!b)

variable {x y : Row} {p : Int} {t u j k n l : Nat} {b d e : Bool}

theorem coordinate (s : Nat) (p : Int) (j u : Nat) (r : p=↑s-↑u+↑j+1) :
    site p j=↑(s+(j/2+2):Nat)-↑u := by
  unfold site station odd
  split <;> simp only [decide_eq_true_eq] at * <;> omega

theorem Original.atStation {s : Nat} (g : Original (run x s) p j true d e)
    (l : j≠1) (r : p=↑s-↑u+↑j+1) (h : s+(j/2+2)≤u) :
    Arrival x (s+(j/2+2)) (site p j) (originalBit j false) u := by
  refine ⟨h,coordinate s p j u r,?_⟩
  rw [run_add]
  exact (g.restore l).1

theorem Track.atStation {s : Nat} (g : Track (run x s) p j true true d e)
    (guard : j=0 → (run x s (p+4) || run x s (p+5))=false)
    (r : p=↑s-↑u+↑j+1) (h : s+(j/2+2)≤u) :
    Arrival x (s+(j/2+2)) (site p j) (signal (odd j) (odd (j/2)) false) u := by
  refine ⟨h,coordinate s p j u r,?_⟩
  rw [run_add]
  exact (g.restore guard).1

theorem Arrival.front (g : Arrival x t p b u) (s : Nat) :
    Rightmost (run x (t+s)) (run (put (run x t) p b) s) (p+↑s) := by
  rw [run_add]
  apply Rightmost.after
  refine ⟨?_,fun i l => (if_neg (by omega : i≠p)).symm⟩
  rw [g.active,put,if_pos rfl]
  simp

theorem Arrival.earlier (g : Arrival x t p b u) (l : t+j<u) :
    run x (t+j) 0=run (put (run x t) p b) j 0 :=
  (g.front j).2 _ (by rw [g.coordinate];omega)

theorem Arrival.reached (g : Arrival x t p b u) (n : Nat) :
    Rightmost (run x (u+n)) (run (put (run x t) p b) (u-t+n)) ↑n := by
  have f := g.front (u-t+n)
  have h := g.ready
  rwa [show t+(u-t+n)=u+n by omega,show p+↑(u-t+n:Nat)=↑n by rw [g.coordinate];omega] at f

theorem Arrival.receiver (g : Arrival x t p b u) :
    let y := put (run x t) p b
    (∀j,t+j<u → run x (t+j) 0=run y j 0) ∧
      Rightmost (run x u) (run y (u-t)) 0 ∧
      Rightmost (run x (u+1)) (run y (u-t+1)) 1 :=
  ⟨fun _ l => g.earlier l,g.reached 0,g.reached 1⟩

theorem Arrival.stable (g : Arrival x t p b u) (e : ∀i, -↑u≤i → x i=y i) :
    Arrival y t p b u := by
  refine ⟨g.ready,g.coordinate,?_⟩
  have a : run x t p=run y t p :=
    light_cone (fun i h _ => e i (by rw [g.coordinate] at h;omega))
  rw [←a,g.active]

/-- l individual operand pins, beginning at ray n. -/
def append (x : Row) (n l : Nat) (a : Nat → Bool) : Row := fun i =>
  if -↑(n+l:Nat)<i ∧ i≤ -↑n then a ((-i).toNat-n) else x i

def alter (a : Nat → Bool) (j : Nat) : Nat → Bool := fun k =>
  if k=j then !a k else a k

variable {a : Nat → Bool}

theorem pin (x : Row) (n : Nat) (a : Nat → Bool) (h : j<l) :
    append x n l a (-↑(n+j:Nat))=a j := by
  rw [append,if_pos (by omega),show (- -↑(n+j:Nat):Int).toNat-n=j by omega]

theorem literal (x : Row) (n : Nat) (a : Nat → Bool) (h : j<l) :
    Rightmost (append x n l a) (append x n l (alter a j)) (-↑(n+j:Nat)) := by
  constructor
  · rw [pin _ _ _ h,pin _ _ _ h,alter,if_pos rfl]
    simp
  intro i g
  rw [append,append]
  split
  · rw [alter,if_neg (by omega)]
  rfl

theorem unchanged (x : Row) (n l : Nat) (a : Nat → Bool) (t : Nat) (i : Int)
    (h : ↑t-i<↑n) : run (append x n l a) t i=run x t i := by
  apply light_cone
  intro p e _
  rw [append,if_neg (by omega)]

theorem Arrival.appended (g : Arrival x t p b u) (h : u<n) (l : Nat) (a : Nat → Bool) :
    Arrival (append x n l a) t p b u := by
  apply g.stable
  intro i r
  rw [append,if_neg (by omega)]

end Rule30.Grid.Revisit.Majority.Higher.Triple
