import Rule30.DoubleRelayBobbinTrackPostBeam

/-! Public false and true windows, with a frozen western observer
inside each window. Either disturbance of the leading site works
with arbitrary replacement of all material strictly east of it. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Beam
open Latch.Duo.East.Blank (Holds bar column carry)
set_option Elab.async false

variable {x y : Row} {q d j : Nat}

theorem ordinary (g : Center.Edge x 0) (r : Holds x 0 q) (d k : Nat) (b : Bool) :
    let e := travel q d 0 b
    (∀j, j<e → run x (date q d k b+j) (post q d k b)=false) ∧
    run x (date q d k b+e) (post q d k b)=true := by
  apply first (by simpa using g) r
  cases b <;> simp

theorem timing (g : Center.Edge x 0) (r : Holds x 0 q) (l : 0<d) (k : Nat) (b : Bool) :
    column x (date q d k b+travel q d 0 b) (post q d k b)=[false,true,true,false] := by
  apply recorded (by simpa using g) r
  · cases b <;> simp
  cases b <;> simp [travel] <;> omega

theorem cell (r : Holds x 0 q) (k : Nat) (b : Bool) (l : j≤d)
    {a : Int} (u : -1≤a) :
    run x (date q d k b+j) (anchor q d k b-↑j+a) =
      run x (base q b+j) (↑(base q b)-↑(2*q+2:Nat)-↑j+a) := by
  rw [scene r (l:=by unfold anchor width;omega)]
  congr 1
  unfold anchor date
  omega

/-- Both readings are obtained on the same trajectory at different
public times. No intermediate bits are used to time the appointments. -/
theorem flight (g : Center.Edge x 0) (r : Holds x 0 q) (pos : 2≤q)
    (k : Nat) (b : Bool) (l : j≤d) :
    bar x (date q d k b+j) (anchor q d k b-↑j)=[false,b,b,false] := by
  have z := cell r k b l (a:=0) (by decide)
  simp only [Int.add_zero] at z
  have h : bar x (date q d k b+j) (anchor q d k b-↑j) =
      bar x (base q b+j) (↑(base q b)-↑(2*q+2:Nat)-↑j) := by
    rw [bar,bar,Int.sub_eq_add_neg (b:=1),Int.sub_eq_add_neg (b:=1),
      cell r k b l (a:=-1) (by decide),z,
      cell r k b l (a:=1) (by decide),cell r k b l (a:=2) (by decide)]
  rw [h]
  cases b
  · simp only [base,Bool.toNat_false,Nat.mul_zero,Nat.zero_add]
    have a := g.after (1+j)
    rw [bar,a.2 _ (by omega),a.2 _ (by omega),a.2 _ (by omega),a.2 _ (by omega)]
  simp only [base,Bool.toNat_true,Nat.mul_one]
  rw [show (↑(q+1:Nat):Int)-↑(2*q+2:Nat)-↑j= -↑(0:Nat)-↑(q+1+j:Nat) by omega]
  exact corners (by simpa using g) (by omega)

theorem receive (g : Center.Edge x 0) (r : Holds x 0 q) (pos : 2≤q)
    (d k : Nat) (b : Bool) :
    (∀j,j<d → run x (date q d k b+j) (post q d k b)=false) ∧
    run x (date q d k b+d) (post q d k b)=b := by
  have a := ordinary g r d k b
  have h := flight g r pos k b (Nat.le_refl d)
  simp only [bar,List.cons.injEq] at h
  exact ⟨fun j l => a.1 j (by cases b <;> simp [travel] <;> omega),h.2.1⟩

theorem empty_west (g : Center.Edge x 0) (r : Holds x 0 q)
    (d k : Nat) (b : Bool) {a : Int} (l : anchor q d k b-↑(2*d:Nat)≤a)
    (u : a<anchor q d k b) : run x (date q d k b) a=false := by
  unfold anchor at l u
  rw [←Nat.add_zero (date q d k b),scene r (l:=by unfold width;omega)]
  apply (g.after _).2
  unfold date at u
  cases b <;> simp [base] at u ⊢ <;> omega

theorem switch (g : Center.Edge x 0) (r : Holds x 0 q)
    (d k : Nat) (b : Bool) (keep : ∀a,anchor q d k b-↑(2*d:Nat)≤a → a<anchor q d k b →
      y a=run x (date q d k b) a) :
    (∀j,j<d → run y j (post q d k b)=false) ∧
      run y d (post q d k b)=y (anchor q d k b) := by
  exact And.symm (carry (a:=anchor q d k b) (d:=d)
    (fun a l u => (keep _ l u).trans (empty_west g r d k b l u)) d (Nat.le_refl _))

end Rule30.DoubleRelay.Bobbin.Track.Post.Beam
