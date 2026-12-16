import Rule30.MovingReelSandReport

/-!
Physical bit addresses in the residual field. Changing the ith input
first changes site 5−143i, irrespective of all subsequent inputs.
The more easterly sites agree. This is a triangular spatial code.
-/
namespace Rule30.MovingReel.Sand
open HiddenTile.Ivy.Fifo (Word)

def Difference (x y : Row) (i : Int) := x i≠y i ∧ ∀j>i,x j=y j

variable {x y : Row} {i r : Int}

theorem Difference.rightmost (h : ∀j>r,x j=y j) (e : x≠y) : ∃i,Difference x y i := by
  have q : ∃j,x j≠y j := by
    apply Classical.byContradiction
    intro l
    exact e (funext (fun j=>Classical.byContradiction (fun b=>l ⟨j,b⟩)))
  obtain ⟨j,a⟩ := q
  suffices l : ∀k : Nat,j+↑k≥r → ∃i,Difference x y i from l (r-j).toNat (by omega)
  intro k
  induction k generalizing r with
  | zero => intro l;exact ⟨j,a,fun _ w=>h _ (by omega)⟩
  | succ k ih =>
    intro l
    by_cases g : x r=y r
    · apply ih (r:=r-1) _ (by omega)
      intro b m
      by_cases u : b=r
      · rwa [u]
      exact h _ (by omega)
    exact ⟨_,g,h⟩

theorem Difference.next (h : Difference x y i) :
    Difference (Rule30.step x) (Rule30.step y) (i+1) := by
  constructor
  · intro e
    rw [Rule30.step,Rule30.step,show i+1-1=i by omega,h.2 (i+1) (by omega),
      h.2 (i+1+1) (by omega)] at e
    exact h.1 ((by decide : ∀a b c d,localRule a c d=localRule b c d → a=b) _ _ _ _ e)
  intro j l
  rw [Rule30.step,Rule30.step,h.2 _ (by omega),h.2 _ (by omega),h.2 _ (by omega)]

theorem Difference.move (h : Difference x y i) (k : Nat) :
    Difference (run x k) (run y k) (i+↑k) := by
  induction k with
  | zero => simpa using h
  | succ k ih => rw [run,run,show i+↑(k+1:Nat)=i+↑k+1 by omega];exact ih.next

theorem Difference.before {k : Nat} (h : Difference (run x k) (run y k) i)
    (g : ∀j>r,x j=y j) : Difference x y (i-↑k) := by
  obtain ⟨q,a⟩ := rightmost g (by intro e;rw [e] at h;exact h.1 rfl)
  have m := a.move k
  have d : i=q+↑k := by
    by_cases l : i<q+↑k
    · exact False.elim (m.1 (h.2 _ l))
    by_cases w : q+↑k<i
    · exact False.elim (h.1 (m.2 _ w))
    omega
  rwa [d,Int.add_sub_cancel]

theorem address (w u v : Word) :
    Difference (code (w++false::u)) (code (w++true::v)) (5-143*↑w.length) := by
  induction w with
  | nil =>
    simp only [List.nil_append,List.length_nil,Int.natCast_zero,Int.mul_zero,Int.sub_zero]
    exact ⟨by rw [firstBit,firstBit];decide,fun j p=>by rw [above _ p,above _ p]⟩
  | cons b w ih =>
    let f := field (Spark.done 0) 1
    have g (s : Word) : run (f s) 132=code s := by
      rw [show 132=Spark.clock 1-Spark.done 0 by decide,show f s=field _ _ _ from rfl,
        flow (by decide) (Nat.le_refl _),normalize 1 0];rfl
    have q (s : Word) (j : Int) (l : -40<j) : f s j=
        run Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.ether (Spark.done 0) j :=
      Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.clear_seam
        (Spark.spaced (Spark.more 0) s) l
    rw [←g,←g] at ih
    have d := ih.before (r:=-40) (fun j l=>(q _ j l).trans (q _ j l).symm)
    rw [List.cons_append,List.cons_append,List.length_cons,
      show (5:Int)-143*↑(w.length+1:Nat)=5-143*↑w.length-↑(132:Nat)-↑(11:Nat) by omega]
    refine Difference.before (r:=5) ?_ (fun j p=>by rw [above _ p,above _ p])
    constructor
    · rw [code,code,gate,gate,if_neg (by simp;omega),if_neg (by simp;omega)]
      exact d.1
    intro j l
    rw [code,code,gate,gate]
    split
    · rfl
    exact d.2 _ l

theorem digit (w v : Word) (b : Bool) :
    let j : Int := 5-143*↑w.length
    code (w++b::v) j=(code w j ^^ b) := by
  dsimp only
  have eq : code (w++[false])=code w := by
    rw [code,code,field,field]
    exact congrArg _ (Spark.trailing w 0 1)
  have g := (address w [] []).1
  rw [eq] at g
  cases b
  · have h := (address w v []).1
    exact (by decide : ∀a b c : Bool,a≠c → b≠c → b=(a ^^ false)) _ _ _ g h
  have h := (address w [] v).1
  rw [eq] at h
  exact (by decide : ∀a b : Bool,a≠b → b=(a ^^ true)) _ _ h

theorem Stored.raw {z : Row} {a b : Bool} {w u : Word} (h : Stored z (w++b::u) a) :
    let j : Int := 5-143*↑w.length
    z j=(code w j ^^ b) := by
  dsimp only
  rw [h.read.2 _ (by omega),digit]

theorem Stored.separate {x y : Row} {a b : Bool} {w u v : Word}
    (h : Stored x (w++false::u) a) (g : Stored y (w++true::v) b) :
    let j : Int := 5-143*↑w.length
    x j≠y j ∧ ∀i,j<i → i<6 → x i=y i := by
  dsimp only
  refine ⟨?_,fun i l r=>?_⟩
  · rw [h.read.2 _ (by omega),g.read.2 _ (by omega)]
    exact (address w u v).1
  rw [h.read.2 _ r,g.read.2 _ r]
  exact (address w u v).2 _ l

end Rule30.MovingReel.Sand
