import Rule30.TransitPostBinary

/-!
A finite input correction specifies an arbitrary contiguous word
just above the addressed digit at the instant of its write. One
correction works for both values of the incoming bit. The compiler
alters the initial data only. It never edits a running machine.
-/
namespace Rule30.Transit.Post
open Ruler (frame)
open Arithmetic (Tape)

def setAt (x : Row) (t : Nat) (j : Int) (v : Bool) : Row :=
  fun i => if i=j ∧ frame x t j≠v then !x i else x i

def place (x : Row) (t : Nat) (j : Int) (w : Tape) : Nat → Row
  | 0 => x
  | m+1 => setAt (place x t j w m) t (j-1-m) (w m)

def cells (x : Row) (t : Nat) (j : Int) : Tape :=
  fun u => frame x t (j-1-u)

variable (x : Row) (t : Nat) (j : Int) (w : Tape) (m : Nat)

theorem setAt.correct (v : Bool) : frame (setAt x t j v) t j=v := by
  by_cases e : frame x t j=v
  · have a : setAt x t j v=x := funext fun _ => if_neg fun h => h.2 e
    rw [a,e]
  have h : Rightmost (setAt x t j v) x j :=
    ⟨by simp [setAt,e],fun _ _ => if_neg fun h => by omega⟩
  exact (show ∀ a b c : Bool, b≠c → a≠b → a=c by decide) _ _ _ e (Ruler.front h t).1

theorem place.outside (a : Int) (e : a<j-m ∨ j≤a) : place x t j w m a=x a := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [place,setAt,if_neg (by omega),ih (by omega)]

theorem place.correct : Arithmetic.Agree m (cells (place x t j w m) t j) w := by
  induction m with
  | zero => intro _ l;omega
  | succ m ih =>
    intro i lo
    rcases Nat.eq_or_lt_of_le (show i≤m by omega) with e|l
    · rw [e,place]
      exact setAt.correct _ _ _ _
    have h : ∀ a, j-1-i≤a → place x t j w (m+1) a=place x t j w m a := by
      intro a p
      rw [place,setAt,if_neg (by omega)]
    exact (Ruler.same h _ _ (Int.le_refl _)).trans (ih _ l)

def custom (n i k : Nat) (v : Row) (b : Bool) (x : Row) : Row :=
  fun j => if j<ray i then v j else send n i k b x j

theorem custom.above (n i k : Nat) (v : Row) (b : Bool) (x : Row) (t : Nat)
    (j : Int) (l : ray i≤j) :
    frame (custom n i k v b x) t j=frame (send n i k b x) t j :=
  Ruler.same (a:=ray i) (fun _ _ => if_neg (by omega)) _ _ l

theorem custom.same {n : Nat} (le : 2≤n) (even : n%2=0)
    (i k : Nat) (v : Row) (b d : Bool) (x y : Row)
    (t : Nat) (l : t≤stage n i) (j : Int) (a : j<ray i) :
    frame (custom n i k v b x) t j=frame (custom n i k v d y) t j := by
  have low (u : Nat) (e : u≤n) (r : Int) (lt : r<14) :
      frame (custom n i k v b x) u r=frame (custom n i k v d y) u r := by
    induction u generalizing r with
    | zero =>
      rw [Ruler.origin,Ruler.origin,custom,custom]
      split
      · rfl
      exact packet.same _ _ _ _ _ _ _ _ _ (by omega)
    | succ u ih =>
      have z (f : Bool) (s : Row) : frame (custom n i k v f s) u 14=true := by
        have g := below i
        rw [custom.above _ _ _ _ _ _ _ _ (by omega)]
        exact (loaded (packet.ok n le (side i) f s) k).before _ (by omega)
      rw [West.tick,West.tick,ih (by omega) _ lt]
      by_cases h : r=13
      · rw [h,show (13:Int)+1=14 by decide,z,z]
        simp [localRule]
      rw [ih (by omega) _ (by omega)]
      by_cases p : r=12
      · rw [p,show (12:Int)+2=14 by decide,z,z]
      rw [ih (by omega) _ (by omega)]
  have hi := below i
  by_cases h : t≤n
  · exact low _ h _ (by omega)
  rw [show t=n+(t-n) by omega,Ruler.add,Ruler.add]
  apply light_cone
  intro r _ z
  by_cases p : r<14
  · exact low _ (by omega) _ p
  unfold stage at l
  have := (travel.exact i).2
  rw [custom.above _ _ _ _ _ _ _ _ (by omega),custom.above _ _ _ _ _ _ _ _ (by omega),
    send,send,(packet.contact le even _ _ _ _).2.1 _ (by omega) (by omega),
    (packet.contact le even _ _ _ _).2.1 _ (by omega) (by omega)]

end Rule30.Transit.Post
