import Rule30.DoubleTapeCascadeFast
import Rule30.DoubleTapeCascadeRewind

/-! Place a guarded source of arbitrary width and contents above a
one-way delay line. The final translation puts the last zero digit
at a fixed station. The prepared cells are independent of edits at
or above the leading edge of the launch cone. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Direction.Cascade.Alarm
open Ruler
set_option Elab.async false

def blocks (n : Nat) := 101*((14*n+1)/101+1)
def finish (n : Nat) := 8*blocks n
def time (n : Nat) := finish n-8
def cut (n : Nat) : Int := 200-finish n
def line (n u : Nat) : Int := 200+finish n-16*u
def src (n : Nat) := line n n

theorem finish.bound (n : Nat) : 112*n+16≤finish n ∧ finish n≤112*n+816 := by
  unfold finish blocks
  omega

private def route (x : Row) (j : Int) (n : Nat) :=
  shift (pull (shift x (j-200)) [] n) (200-src n)

def mount (x : Row) (j : Int) (n : Nat) := rewind (route x j n) (cut n) 0 (finish n)

variable {x y : Row} {j : Int} {n : Nat}

theorem mount.patch (x : Row) (j : Int) (n : Nat) (i : Int)
    (lo : i<cut n-10*finish n-240) : mount x j n i=stock 0 i :=
  rewind.lower _ _ _ _ _ (Int.lt_of_lt_of_le lo (edge.size _ _))

private theorem route.upper (x : Row) (j : Int) (n : Nat) (i : Int) (hi : src n≤i) :
    route x j n i=x (i-src n+j) := by
  rw [route,shift,pull.upper _ _ _ _ (by omega),shift,show i+(200-src n)+(j-200)=i-src n+j by omega]

theorem mount.upper (x : Row) (j : Int) (n : Nat) (i : Int) (hi : src n≤i) :
    mount x j n i=x (i-src n+j) := by
  have le : cut n≤src n := by unfold cut src line finish blocks;omega
  rw [mount,rewind.upper _ _ _ _ _ (by omega),route.upper _ _ _ _ hi]

theorem mount.preserve (x : Row) (j : Int) (n t : Nat) (i : Int) (hi : j≤i) :
    frame (mount x j n) t (src n+(i-j))=frame x t i := by
  have eq (a : Int) (h : src n≤a) : mount x j n a=shift x (j-src n) a := by
    rw [mount.upper _ _ _ _ h,shift,show a-src n+j=a+(j-src n) by omega]
  rw [Ruler.same eq _ _ (by omega),move,shift,show src n+(i-j)+(j-src n)=i by omega]

private theorem route.done (x : Row) (j : Int) (n : Nat) (i : Int) (lo : i<src n) :
    frame (route x j n) (8*n) i=profile (src n) i := by
  rw [route,move,shift,pull.done _ _ _ _ (by omega),stream,profile,profile,
    show i+(200-src n)-200=i-src n by omega]

theorem mount.lower (n : Nat) (eq : ∀ i, j≤i → i<j+16*n → x i=y i) :
    ∀ i<src n, mount x j n i=mount y j n i := by
  have high (i : Int) (lo : src n≤i) (hi : i<src n+2*↑(8*n:Nat)) :
      route x j n i=route y j n i := by
    rw [route.upper _ _ _ _ lo,route.upper _ _ _ _ lo,eq _ (by omega) (by omega)]
  have low (i : Int) (hi : i<src n) :
      frame (route x j n) (8*n) i=frame (route y j n) (8*n) i := by
    rw [route.done _ _ _ _ hi,route.done _ _ _ _ hi]
  have band (i : Int) (lo : cut n≤i) (hi : i<cut n+2*finish n) :
      mount x j n i=mount y j n i := by
    rw [mount,mount,rewind.upper _ _ _ _ _ lo,rewind.upper _ _ _ _ _ lo]
    by_cases h : i<src n
    · exact unique high low _ h
    exact high _ (by omega) (by unfold cut src line at *;omega)
  have early (i : Int) (lo : i<cut n) :
      frame (mount x j n) (finish n) i=frame (mount y j n) (finish n) i := by
    rw [mount,mount,rewind.done _ _ _ _ _ lo,rewind.done _ _ _ _ _ lo]
  intro i hi
  by_cases h : i<cut n
  · exact unique band early _ h
  exact band _ (by omega) (by unfold cut src line at *;omega)

theorem mount.stock (x : Row) (j : Int) (n : Nat) (i : Int) (lo : i<200) :
    run (mount x j n) (finish n) i=stock 0 i := by
  have a := rewind.done (route x j n) (cut n) 0 (finish n) (i-finish n)
    (by unfold cut;omega)
  rw [frame,Int.sub_add_cancel] at a
  rw [mount,a,Compass.stock,Compass.stock]
  exact bit.same (by unfold finish blocks;omega)

private theorem pullThrough (u : Row) (n k : Nat) (hi : k≤n) :
    frame (pull u [] n) (8*k)=pull (frame u (8*k)) [] (n-k) := by
  induction k with
  | zero => rw [Nat.mul_zero,Ruler.origin,Ruler.origin,Nat.sub_zero]
  | succ k ih =>
    rw [Nat.mul_succ,add,add,ih (by omega),show n-k=n-(k+1)+1 by omega,pull.step]

theorem mount.waiting (x : Row) (j : Int) (n u : Nat) (h : u≤n) (i : Int)
    (lo : cut n≤i) (hi : i≤214-8*u) :
    frame (mount x j n) (8*u) i=profile (line n u) i := by
  have small : i+(200-src n)<anchor (n-u)-110*↑(n-u:Nat) := by
    unfold anchor src line finish blocks
    omega
  rw [mount,Ruler.same (rewind.upper _ _ _ _) _ _ lo,route,move,shift,
    pullThrough _ _ _ h,pull.short _ _ _ small,profile,profile,
    show i+(200-src n)-anchor (n-u)=i-line n u by unfold src line anchor;omega]

theorem mount.live (guard : frame x (8*n) (j+1)=true) (u : Nat) (lo : n≤u)
    (hi : u≤blocks n) :
    let z := frame (mount x j n) (8*u)
    z (line n u)=frame x (8*n) j ∧ z (line n u+1)=true ∧
      ∀ i, cut n≤i → i<line n u → z i=profile (line n u) i := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le lo
  clear lo
  induction d with
  | zero =>
    rw [Nat.add_zero]
    have a := mount.preserve x j n (8*n) j (by omega)
    have b := mount.preserve x j n (8*n) (j+1) (by omega)
    rw [Int.sub_self,Int.add_zero] at a
    rw [show j+1-j=1 by omega,guard] at b
    refine ⟨a,b,?_⟩
    intro i l h
    rw [mount,Ruler.same (rewind.upper _ _ _ _) _ _ l,route.done _ _ _ _ h]
    rfl
  | succ d ih =>
    let u := n+d
    obtain ⟨v,g,w⟩ := ih (by omega)
    rw [show n+(d+1)=u+1 by unfold u;omega]
    change u+1≤blocks n at hi
    change frame _ (8*u) (line n u)=_ at v
    change frame _ (8*u) (line n u+1)=_ at g
    change ∀ i, cut n≤i → i<line n u → frame _ (8*u) i=profile (line n u) i at w
    have lineStep : line n (u+1)=line n u-16 := by unfold line;omega
    have bound : cut n≤line n u-16 := by unfold cut line finish;omega
    have stage : Stage (frame (mount x j n) (8*u)) (line n u-16) 0 := by
      refine ⟨?_,by rw [show line n u-16+17=line n u+1 by omega,g]⟩
      intro i lt
      exact (w _ (by omega) (by omega)).trans (profile.word _ _ lt)
    rw [Nat.mul_succ,add,lineStep]
    obtain ⟨_,v',g'⟩ := stage.run
    rw [Int.sub_add_cancel,borrow,v,decide_eq_true (by decide),Bool.and_true] at v'
    refine ⟨v',g',?_⟩
    intro i l h
    rw [←profile.advance _ _ h]
    exact light_cone (fun k low high => w _ (by omega) (by omega))

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Direction.Cascade.Alarm
