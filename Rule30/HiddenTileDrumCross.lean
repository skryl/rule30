import Rule30.HiddenTileDrumEcho
import Rule30.CompassQueueFlareCoast

/-! A stationary disturbance can be followed without guessing
anything east of a short prefix. A step keeps the next prefix
starting at its first discrepancy. -/
namespace Rule30.HiddenTile.Drum.Absorb
open Center (word_bit)
open Center.Reverse (short tail)
open Center.Reverse renaming word → segment
open Watched.Control.Motion.Vault.Ray (hop hop_bit)
open Rotor.Front.Pair.Compass.Queue.Flare.Coast (trimmed extension)

def Past (x : Row) (j d t : Nat) :=
  d≤t ∧ ∀ r, t≤r+d → r≤t →
    Before (run x r) (field r) j ∧ (r<t → pass x (fixed j) r)

def Report (x : Row) (j t lo hi : Nat) :=
  ∃ u, First x u ∧ (u%91=0 ∨ u%91=71) ∧
    t+7*j+lo≤u+90 ∧ u+90≤t+7*j+hi

def Good (p w g d z lo hi : Nat) :=
  ∀ (x : Row) (j t : Nat), g≤j → Past x j d t → (t+7*j)%91=p →
    segment (run x t) j w=z → (∀ r<t, ¬alarm.fires (run x r)) → Report x j t lo hi

variable {x : Row} {j t p w g d z m lo hi : Nat}

theorem Past.west (a : Past x j d t) : Before (run x t) (field t) j :=
  (a.2 _ (by omega) (by omega)).1

theorem forget {u : Nat} (a : Past x j d t) (h : u≤d) : Past x j u t :=
  ⟨by have := a.1;omega,fun r l k => a.2 r (by omega) k⟩

theorem branch (f : ∀ b : Fin 2, Good p (w+1) g d (z+2^w*b.val) lo hi) : Good p w g d z lo hi := by
  intro x j t l a e h
  obtain ⟨b,k⟩ := extension (run x t) j w 1
  rw [h] at k
  exact f b x j t l a e k

theorem offset (x : Row) (i : Int) (m w : Nat) :
    segment x i (m+w)>>>m=segment x (i+↑m) w := by
  induction m generalizing i with
  | zero => simp
  | succ m ih =>
    rw [show m+1+w=m+w+1 by omega,show m+1=1+m by omega,
      Nat.shiftRight_add,Nat.shiftRight_eq_div_pow _ 1,show (2:Nat)^1=2 by decide,
      tail,ih,show i+1+↑m=i+↑(1+m) by omega]

theorem forward (x : Row) (i : Int) (w : Nat) :
    segment (step x) (i+1) w=hop (segment x i (w+2))%2^w := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_mod_two_pow]
  by_cases l : j<w
  · rw [decide_eq_true l,Bool.true_and,word_bit _ _ l,step,hop_bit,
      word_bit _ _ (by omega),word_bit _ _ (by omega),word_bit _ _ (by omega)]
    congr 2 <;> omega
  rw [decide_eq_false l,Bool.false_and]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short ..)
    (Nat.pow_le_pow_right (by decide) (by omega)))

def next (p w z : Nat) := hop (segment (field p) (-2) 2+4*z)%2^w

theorem readNext (a : Before x (field t) j) (e : (t+7*j)%91=p)
    (h : segment x j w=z) : segment (step x) (↑j-1) w=next p w z := by
  have b : segment x (↑j-2) (w+2)=segment (field p) (-2) 2+4*z := by
    have v : x (↑j-2)=field p (-2) := (a _ (by omega)).trans (congruent (by omega))
    have u : x (↑j-2+1)=field p (-2+1) := (a _ (by omega)).trans (congruent (by omega))
    rw [segment,segment,v,u,show (↑j:Int)-2+1+1=↑j by omega,h]
    conv => rhs;rw [segment,segment,segment]
    omega
  rw [show (↑j:Int)-1=↑j-2+1 by omega,forward,b]
  rfl

theorem progress (l : m≤w) (v : 1≤g) (r₀ : 7*m≤hi+6)
    (b : next p w z%2^m=segment (field (p+1)) (-1) m)
    (f : Good ((p+85+7*m)%91) (w-m) (g+m-1) 0 (next p w z>>>m)
      (lo+6-7*m) (hi+6-7*m)) : Good p w g d z lo hi := by
  intro x j t a h e u quiet
  have y : (↑(j+m-1):Int)=↑j-1+↑m := by omega
  have s : segment (run x (t+1)) (↑j-1) w=next p w z := readNext h.west e u
  have earlier : ∀ r<t+1, ¬alarm.fires (run x r) := by
    intro i li
    by_cases q : i=t
    · subst i;exact h.west.silent (by omega)
    exact quiet i (by omega)
  suffices z : Past x (j+m-1) 0 (t+1) by
    obtain ⟨i,c,q,b₁,b₂⟩ := f x (j+m-1) (t+1) (by omega) z (by omega)
      (by rw [y,←offset,Nat.add_sub_of_le l,s]) earlier
    exact ⟨i,c,q,by omega,by omega⟩
  have r : Before (run x (t+1)) (field (t+1)) (↑j-1) := by
    rw [run,←advance]
    exact h.west.next ⟨by omega,by omega,by omega⟩
  rw [←s,trimmed _ _ l] at b
  refine ⟨by omega,?_⟩
  intro i li hi
  rw [show i=t+1 by omega]
  refine ⟨?_,by omega⟩
  intro k hk
  by_cases q : k<↑j-1
  · exact r k q
  let n := (k-(↑j-1:Int)).toNat
  have nk : (↑j:Int)-1+↑n=k := by unfold n;omega
  have nm : n<m := by unfold n;omega
  have c := congrArg (fun u : Nat => u.testBit n) b
  dsimp only at c
  rw [word_bit _ _ nm,word_bit _ _ nm,nk] at c
  exact c.trans (congruent (by omega))

end Rule30.HiddenTile.Drum.Absorb
