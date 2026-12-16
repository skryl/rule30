import Rule30.MovingReelSpoolEnd

/-!
One complete controller sweep. The original input occupies the
odd frames of the archive. Every later even frame belongs to the
new stream, followed by its single end marker.
-/
namespace Rule30.MovingReel.Spool
open DoubleRelay.Bobbin.Track (Controller Alphabet Ready)
open Rotor.Front.Pair.Compass.Queue.Flare (bit)

variable {α : Type} (a : Alphabet α) (c : Controller α)
variable {n r : Nat} {w v : List α}

def pass (w : List α) := install a w (route c w)
def Small (r : Nat) := ∀x b,(c.output b x).length≤r
def budget (r n : Nat) := (2*r+3)*n+4

theorem cost (v u : List α) :
    (interleave v u).length=2*max v.length u.length := by
  induction v,u using interleave.induct with
  | case1 => rw [interleave];rfl
  | _ => rw [interleave,List.length_cons,List.length_cons];simp only [List.length_cons,List.length_nil] at *;omega

theorem sum {β : Type} (f : α → List β) (h : ∀x,(f x).length≤r) (w : List α) :
    (w.flatMap f).length≤r*w.length := by
  induction w with
  | nil => simp
  | cons x w ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ]
    have := h x;omega

theorem space (s : Small c r) (w : List α) :
    (finish (archive w++route c w)).length≤budget r w.length := by
  have h (x : α) : (both c x).length≤2*r := by
    rw [both,cost]
    have := s x false
    have := s x true
    omega
  have g (x : α) : (shift (α:=α) (c.flag x)).length≤1 := by
    rw [shift];split <;> simp
  rw [finish,List.length_append,List.length_map,List.length_append,arity,budget,
    Nat.add_mul (2*r),Nat.mul_assoc]
  have d : (route c w).length≤2*(r*w.length)+w.length := by
    rw [route]
    split
    · simp
    · apply Nat.le_trans (sum (localFrames c) (r:=2*r) (fun x=>?_) w)
      · rw [Nat.mul_assoc];omega
      rw [localFrames,cost,List.length_nil]
      have := s x false;omega
    · apply Nat.le_trans (sum (toggled c) (r:=2*r+1) (fun x=>?_) w)
      · rw [Nat.add_mul,Nat.mul_assoc,Nat.one_mul];omega
      rw [toggled,List.length_append]
      have := h x
      have := g x;omega
    rw [List.length_append,flags]
    have l := sum _ g w
    have p := sum _ h w
    rw [Nat.mul_assoc] at p
    omega
  simp only [List.length_cons,List.length_nil]
  omega

theorem physical (hw : Ready c w) (s : Small c r) (l : budget r w.length≤n) :
    output a (pass a c w) n=(DoubleRelay.Bobbin.Track.step c w).map some++[none] := by
  rw [pass,enough a _ _ (Nat.le_trans (space c s w) l),routed c hw]

theorem empty (hw : Ready c w) :
    accepts a (pass a c w) ↔ DoubleRelay.Bobbin.Track.step c w=[] := by
  rw [pass,verdict,routed c hw]

theorem input (w : List α) (l : n≤w.length) :
    read (alphabet a) (pass a c w) (2*n+1)=(w[n]?).map some := old a w _ l

theorem distinguish (e : pass a c v=pass a c w) : v=w := by
  have h (i : Nat) (p : i≤v.length) (q : i≤w.length) : (v[i]?).map some=(w[i]?).map some := by
    rw [←input a c v p,←input a c w q,e]
  apply List.ext_getElem?
  intro i
  by_cases d : min v.length w.length<i
  · have g := h (min v.length w.length) (by omega) (by omega)
    by_cases k : v.length<w.length
    · rw [Nat.min_eq_left (by omega),List.getElem?_eq_none (by omega),List.getElem?_eq_getElem k] at g
      contradiction
    by_cases k : w.length<v.length
    · rw [Nat.min_eq_right (by omega),List.getElem?_eq_getElem k,List.getElem?_eq_none (by omega)] at g
      contradiction
    rw [List.getElem?_eq_none (by omega),List.getElem?_eq_none (by omega)]
  have g := h i (by omega) (by omega)
  cases f : v[i]? <;> cases q : w[i]? <;> simp [f,q] at g ⊢ <;> exact g

theorem bounded (s : Small c r) (w : List α) (j : Int)
    (l : j<edge (alphabet a) (budget r w.length) ∨ -17<j) : pass a c w j=bit (246+j) := by
  apply finite
  have h := Nat.mul_le_mul_left (width (alphabet a)) (space c s w)
  unfold edge at *
  omega

end Rule30.MovingReel.Spool
