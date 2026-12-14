import Rule30.QuickLifetimeResult

/-!
The remote data and the entire terminated suffix stay recoverable
on a right-moving ray, including after an arbitrary sequence of
the single-site commands. Recovery compares equal physical times.
-/
namespace Rule30.Quick.Seven.Life
open Jump (time saved)

def Cone (z u : Row) (t : Nat) := ∀ i : Int, 9+↑t≤i → u i=run z t i
def End (u : Row) (b : Int) := u b=true ∧ ∀ i, b<i → u i=false

variable {z u y v : Row} {b c : Int} {t : Nat}

theorem Cone.advance (h : Cone z u t) (s : Nat) : Cone z (run u s) (t+s) := by
  induction s with
  | zero => exact h
  | succ s ih =>
    intro i l
    rw [show t+(s+1)=t+s+1 by omega,run,run,step,step,
      ih _ (by omega),ih _ (by omega),ih _ (by omega)]

theorem Cone.edit (h : Cone z u t) (x : Bool) : Cone z (write u x) t := by
  intro i l
  rw [write,if_neg (by omega),h i l]

theorem Cone.visits (h : Cone z u t) (p : Port u) (f : Policy) (k : Nat) :
    Cone z (visit f u k) (t+timeAt f (u 8) k) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [visit,timeAt,←(scanned p f k).2,←Nat.add_assoc]
    exact (ih.edit _).advance _

theorem End.forward (a : End z b) (t : Nat) : End (run z t) (b+↑t) := by
  induction t with
  | zero => simpa only [Int.natCast_zero,Int.add_zero,run] using a
  | succ t ih =>
    constructor
    · rw [run,step,show b+↑(t+1:Nat)-1=b+↑t by omega,ih.1,ih.2 _ (by omega),ih.2 _ (by omega)]
      rfl
    intro i l
    rw [run,step,ih.2 _ (by omega),ih.2 _ (by omega),ih.2 _ (by omega)]
    rfl

theorem End.cone (a : End z b) (l : 9≤b) (h : Cone z u t) : End u (b+↑t) := by
  have y := a.forward t
  exact ⟨(h _ (by omega)).trans y.1,fun _ m => (h _ (by omega)).trans (y.2 _ m)⟩

private theorem descend (a : End z b) (q : End y c) (j : Int)
    (p : ∀ i, j+1≤i → Rule30.step z i=Rule30.step y i) (i : Int) (l : j≤i) : z i=y i := by
  by_cases h : max b c<i
  · rw [a.2 i (by omega),q.2 i (by omega)]
  have g := p (i+1) (by omega)
  rw [step,step,show i+1-1=i by omega,descend a q j p (i+1) (by omega),
    descend a q j p (i+1+1) (by omega)] at g
  unfold localRule at g
  cases r : (y (i+1)||y (i+1+1)) <;> simp [r] at g <;>exact g
termination_by (max b c+1-i).toNat
decreasing_by all_goals omega

theorem independent (a : End z b) (q : End y c)
    (h : Cone z u t) (g : Cone y v t) (e : ∀ i : Int, 9+↑t≤i → u i=v i) :
    ∀ i : Int, 9≤i → z i=y i := by
  have same (i : Int) (l : 9+↑t≤i) : run z t i=run y t i :=
    (h i l).symm.trans ((e i l).trans (g i l))
  clear h g e
  induction t with
  | zero => exact same
  | succ t ih =>
    apply ih
    exact descend (a.forward t) (q.forward t) _ (fun i l => same i (by omega))

variable (n : Nat) (g : Fin 16) (a b : Bool) (w : List Bool)

theorem extent : End ((code n g).row (a::b::w)) (↑(time n)+38+↑w.length) := by
  rw [encoded]
  constructor
  · rw [after];exact (Watched.terminated w).1
  intro i l
  obtain ⟨j,rfl⟩ : ∃ j : Nat, i=↑(time n)+38+↑j := ⟨(i-↑(time n)-38).toNat,by omega⟩
  rw [after]
  exact (Watched.terminated w).2 _ (by omega)

theorem recover {c d : Bool} {s : List Bool}
    (h : Cone ((code n g).row (a::b::w)) u t)
    (q : Cone ((code n g).row (c::d::s)) v t)
    (e : ∀ i : Int, 9+↑t≤i → u i=v i) : a=c ∧ b=d ∧ w=s := by
  have same := independent (extent n g a b w) (extent n g c d s) h q e
  rw [encoded,encoded] at same
  have x := same ↑(Jump.first n) (by unfold Jump.first;omega)
  have y := same ↑(Jump.second n) (by unfold Jump.second;omega)
  rw [raw,raw n g c d,if_pos rfl,if_pos rfl] at x
  have l : (↑(Jump.second n):Int)≠↑(Jump.first n) := by unfold Jump.second Jump.first;omega
  rw [raw,raw n g c d,if_neg l,if_neg l,if_pos rfl,if_pos rfl] at y
  have r : saved w=saved s := by
    apply Nat.eq_of_testBit_eq
    intro j
    have s1 := same (↑(time n)+38+↑j) (by omega)
    rw [after,after] at s1
    exact s1
  apply Jump.recover n g a b w (k:=0)
  intro j
  rw [Jump.encoded,Jump.encoded,x,y,r]

theorem archive (f : Policy) (k : Nat) :
    let z := (sourceCode n g).row (a::b::w)
    let x := Program.value g a b
    let u := run z (atCue n x)
    let t := atCue n x+timeAt f x k
    Cone z (visit f u k) t ∧ End (visit f u k) (↑(time n)+38+↑w.length+↑t) := by
  obtain ⟨_,p,e⟩ := load n g a b w
  have h : Cone ((sourceCode n g).row (a::b::w))
      (run ((sourceCode n g).row (a::b::w)) (atCue n (Program.value g a b)))
      (atCue n (Program.value g a b)) := fun _ _ => rfl
  have y := h.visits p f k
  rw [e] at y
  exact ⟨y,(extent n (complement g) a b w).cone (by omega) y⟩

end Rule30.Quick.Seven.Life
