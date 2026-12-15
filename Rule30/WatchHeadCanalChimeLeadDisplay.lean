import Rule30.WatchHeadCanalChimeLead

/-! For every Fast clock the first m taps realize any m given
bits at exactly one of the first 2^m multiples of thirteen. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Chime.Lead
open Fast (Clock)
open Compass.Pulse (Word)
namespace Display

def agrees (q : Clock) (f : Nat → Bool) (m j : Nat) :=
  ∀i<m,q.row (13*j) (q.tap i)=f i

def seek (q : Clock) (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | m+1 =>
    let j := seek q f m
    if q.row (13*j) (q.tap m)=f m then j else j+2^m

variable (q : Clock) (f : Nat → Bool)

theorem advance (m j : Nat) :
    q.row (13*(j+2^m)) (q.tap m)=(!q.row (13*j) (q.tap m)) := by
  rw [Nat.mul_add,Nat.mul_comm 13 (2^m),q.stride,decide_eq_true (by decide),Bool.xor_true]

theorem lower (m j i : Nat) (h : i<m) :
    q.row (13*(j+2^m)) (q.tap i)=q.row (13*j) (q.tap i) := by
  rw [Nat.mul_add,Nat.mul_comm 13 (2^m)]
  exact q.periodic _ _ _ _ (q.decreasing h)

theorem chosen (m : Nat) : seek q f m<2^m ∧ agrees q f m (seek q f m) := by
  induction m with
  | zero => exact ⟨by rw [seek];decide,fun i l => by omega⟩
  | succ m ih =>
    rw [seek,Nat.pow_succ]
    split
    · rename_i h
      refine ⟨by omega,?_⟩
      intro i l
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ l) with p|rfl
      · exact ih.2 _ p
      exact h
    rename_i h
    refine ⟨by omega,?_⟩
    intro i l
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ l) with p|rfl
    · rw [lower q _ _ _ p,ih.2 _ p]
    rw [advance,Bool.eq_not_of_ne h,Bool.not_not]

theorem unique {m j : Nat} (h : j<2^m) (e : agrees q f m j) : seek q f m=j := by
  induction m generalizing j with
  | zero => rw [seek];omega
  | succ m ih =>
    rw [Nat.pow_succ] at h
    rw [seek]
    by_cases l : j<2^m
    · rw [ih l (fun i u => e i (by omega)),if_pos (e m (by omega))]
    let k := j-2^m
    have b : k<2^m := by unfold k;omega
    have z : j=k+2^m := by unfold k;omega
    rw [z] at e
    have g : agrees q f m k := by
      intro i u
      rw [←lower q _ _ _ u]
      exact e _ (by omega)
    have t := e m (by omega)
    rw [advance] at t
    rw [ih b g,if_neg (by rw [←t];simp),←z]

/-- Six visible bits. The first indicates at most one remaining
letter. The second is the head. The other four contain the first
four symbols with initial zero padding on short words. -/
def window : Word → Input
  | [] => (false,false,false,false)
  | [a] => (false,false,false,a)
  | [a,b] => (false,false,a,b)
  | [a,b,c] => (false,a,b,c)
  | a::b::c::d::_ => (a,b,c,d)

def data (v : Word) : Nat → Bool
  | 0 => decide (v.length≤1)
  | 1 => v.headD false
  | 2 => (window v).1
  | 3 => (window v).2.1
  | 4 => (window v).2.2.1
  | _ => (window v).2.2.2

def index (v : Word) := seek q (data v) 6
def shift (v : Word) := 26*index q v
def date (n : Nat) (v : Word) := 2048*n+shift q v
def field (x : Row) := (x (q.tap 2),x (q.tap 3),x (q.tap 4),x (q.tap 5))

theorem bound (v : Word) : shift q v<2048 := by
  have h : index q v<64 := (chosen q (data v) 6).1
  unfold shift
  omega

theorem separated (v w : Word) {n m : Nat} (h : n<m) : date q n v<date q m w := by
  have := bound q v
  unfold date
  omega

theorem holding (p : q.P=2) (n j : Nat) (v : Word) (e : agrees q (data v) 6 j) :
    let x := Ruler.frame q.x (2048*n+26*j)
    x (q.tap 0)=decide (v.length≤1) ∧ x (q.tap 1)=v.headD false ∧
    field q x=window v := by
  have g (i : Nat) (l : i<6) :
      Ruler.frame q.x (2048*n+26*j) (q.tap i)=data v i := by
    rw [show 2048*n+26*j=q.P*(13*j+2^6*(16*n)) by rw [p];omega,←Clock.row]
    exact (q.periodic _ _ _ _ (q.decreasing l)).trans (e _ l)
  dsimp only
  refine ⟨g 0 (by decide),g 1 (by decide),?_⟩
  rw [field,g 2 (by decide),g 3 (by decide),g 4 (by decide),g 5 (by decide)]
  rfl

theorem literal (p : q.P=2) (n : Nat) (v : Word) :
    let x := Ruler.frame q.x (date q n v)
    x (q.tap 0)=decide (v.length≤1) ∧ x (q.tap 1)=v.headD false ∧
    field q x=window v := holding q p n (index q v) v (chosen q (data v) 6).2

end Display
end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Chime.Lead
