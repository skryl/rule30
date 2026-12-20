import Rule30.HiddenFollowWanderTable
import Rule30.HiddenFollowWanderStation
import Rule30.HiddenFollowPairBridge
import Rule30.HiddenFollowPhaseTapInput

/-!
Finite assembler. The branch histories do not enter this function.
Install only the query masks, the commands of each independent row
and the payload literals. Padding is determined by dimensions alone.
-/
namespace Rule30.HiddenFollow.Phase.Wander.Count
open Pair (Bits Initial)
open Tally (Section Placed patch)
open Bridge (Arrival)
open Ruler (frame)

variable {m k n : Nat} {f g : Bits}

def mask (n m : Nat) (f : Bits) : Bits := fun i =>
  let z := (i-365*m)/stride m
  if slot m z=i ∧ z<n then f z else false

def pad (m n : Nat) := (796-(n*(164*m+20))%796)%796

def tape (b : Rows m) (n : Nat) := program b n ++ copies .hold (pad m n)

def setup (b : Rows m) (n : Nat) := code (tape b n)++[Section.sample]

def row (b : Rows m) (n : Nat) (f g : Bits) :=
  Pair.Converter.install 0
    (patch (fun i => Tap.background 22 (-1-i).toNat) 0 22 (setup b n))
    (mask n m f) (mask n m g)

theorem present (h : Initial f g k) (l : k<n) (m : Nat) :
    Initial (mask n m f) (mask n m g) (slot m k) := by
  have e : (slot m k-365*m)/stride m=k := by
    rw [slot,Nat.add_sub_cancel_left,Nat.mul_div_cancel _ (by unfold stride;omega)]
  constructor
  · simp only [mask,e,l,and_self,if_true]
    exact h.1
  intro i q
  dsimp only [mask]
  split
  · rename_i a
    apply h.2
    apply Nat.lt_of_mul_lt_mul_right (a:=stride m)
    unfold slot at a q
    omega
  rfl

theorem launch (b : Rows m) (h : Initial f g k) (l : k<n) :
    Arrival (row b n f g) 0 22 State.low (744+340*slot m k) :=
  Pair.Converter.active _ _ _ _ (present h l m)

theorem waiting (b : Rows m) (h : ∀k,k<n → (f k && g k)=false) (t : Nat) :
    Border (frame (row b n f g) t) 0 (22+t) := by
  apply Pair.Converter.absent
  intro i
  dsimp only [mask]
  split
  · rename_i l
    exact h _ l.2
  rfl

theorem loaded (b : Rows m) (n : Nat) (f g : Bits) : Placed (row b n f g) 0 22 (setup b n) :=
  (Tally.installed _ _ _ _).congr (fun i l => (Pair.Converter.west _ _ _ _ i l).symm)

theorem shorten {x : Row} {j : Int} {p : Nat} {u v : List Cmd}
    (h : Placed x j p (code (u++v)++[.sample])) : Placed x j p (code u++[.sample]) := by
  rw [rotate,(algebra true u v).2.2.2.2.2,←List.cons_append] at h
  rw [rotate]
  exact take h

theorem sub (b : Rows m) (f g : Bits) (l : k≤n) :
    Placed (row b n f g) 0 22 (code (program b k)++[.sample]) := by
  have h : ∀r,k≤r → Placed (row b n f g) 0 22 (code (program b r)++[.sample]) →
      Placed (row b n f g) 0 22 (code (program b k)++[.sample]) := by
    intro r e
    induction r with
    | zero => rw [show k=0 by omega];exact id
    | succ r ih =>
      intro c
      by_cases a : k=r+1
      · rwa [a]
      rw [program] at c
      exact ih (by omega) (shorten c)
  exact h n l (shorten (v:=copies .hold (pad m n)) (loaded _ _ _ _))

theorem west (b : Rows m) (n : Nat) (f g : Bits) (i : Int)
    (l : i< -↑(Tally.width (setup b n))) :
    row b n f g i=Tap.background 22 (-1-i).toNat := by
  rw [row,Pair.Converter.west _ _ _ _ i (by omega),
    Tally.untouched _ _ _ _ i (.inl (by omega))]

theorem east (b : Rows m) (n : Nat) (f g : Bits) (i : Int) (l : 764+390*↑(slot m n)≤i) :
    row b n f g i=(Pair.cell false false).testBit ((i-764)%390).toNat := by
  have q : ∀r,slot m n≤r → mask n m f r=false ∧ mask n m g r=false := by
    intro r u
    dsimp only [mask]
    split
    · rename_i e
      have w := Nat.mul_lt_mul_of_pos_right e.2 (show 0<stride m by unfold stride;omega)
      unfold slot at e u
      omega
    exact ⟨rfl,rfl⟩
  have h := (Pair.exterior _ _ (fun _ => false) 0 _ (fun _ _ => rfl) q).2
    (i-(0+748)) (by unfold Pair.home;omega)
  rw [row,Pair.Converter.install,if_neg (by omega),if_neg (by omega),h,
    show i-(0+748)-16=i-764 by omega]

theorem aligned (b : Rows m) (n : Nat) :
    ∃q,Tally.width (setup b n)=1194*q ∧ (13*q)%34=Tally.shift (setup b n)%34 := by
  have q : Tally.shift (setup b n)=shift (tape b n)+13 := by
    rw [setup,rotate,Tally.shift]
    have z (v : List Cmd) : Tally.shift (remain v)=shift v := by
      induction v with
      | nil => rfl
      | cons a v ih =>
        cases a <;> simp only [remain,Cmd.extra,List.nil_append,List.cons_append,Tally.shift,
          shift,Cmd.phase,Section.advance,ih] <;> omega
    rw [z,Section.advance,Nat.add_comm]
  rw [q,setup,(sizes _).2.2,tape,(algebra true _ _).1,(algebra true _ _).2.1,
    (sequence _ _).1,(sequence _ _).2.1,(copies_size _ _ true).1,(copies_size _ _ true).2.1]
  let a := n*(164*m+20)
  let s := n*(310*m+20)
  have w : n*width m=1194*s+3789*a := by
    rw [show width m=1194*(310*m+20)+3789*(164*m+20) by unfold width;omega,Nat.mul_add,
      Nat.mul_left_comm n 1194,Nat.mul_left_comm n 3789]
  have p : n*clock m=13*s+19*a := by
    rw [show clock m=13*(310*m+20)+19*(164*m+20) by unfold clock;omega,Nat.mul_add,
      Nat.mul_left_comm n 13,Nat.mul_left_comm n 19]
  refine ⟨s+pad m n+1+2526*((a+pad m n)/796),?_⟩
  unfold pad a at *
  omega

theorem tail (b : Rows m) (n : Nat) (f g : Bits) :
    Tap.Supply (row b n f g) (0-↑(Tally.width (setup b n))) (22+Tally.shift (setup b n)) := by
  apply Tap.supply
  intro i l
  obtain ⟨q,e,g⟩ := aligned b n
  rw [west _ _ _ _ _ (by omega),Tap.background,Tap.background,body,body,
    show (-1-i).toNat%1194=(0-↑(Tally.width (setup b n))-1-i).toNat%1194 by omega,
    show (22+13*((-1-i).toNat/1194))%34=
        (22+Tally.shift (setup b n)+13*((0-↑(Tally.width (setup b n))-1-i).toNat/1194))%34 by omega]

end Rule30.HiddenFollow.Phase.Wander.Count
