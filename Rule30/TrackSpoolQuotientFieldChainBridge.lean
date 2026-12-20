import Rule30.TrackSpoolQuotientFieldChainPositions

/-!
The longer clock differences can be positive while the selected
local phases go either way. Restore a pair across a full large
period, then use the short bridge either forward or backward.
The bridge fixes its low bit and can only translate its high bit
by a constant independent of both data bits.
-/
namespace Rule30.TrackSpool.Quotient.Field.Chain
open Window
open Ruler (frame)

def bias (g : Schedule) (b : Bool) (i : Nat) :=
  (build g 0 (shifted (lane b)) 1780).b.testBit i
def offset (c : Bool) (z : Pair) : Pair := (z.1,z.2 ^^ c)

variable {x y : Row} {n d : Nat} {s g : Schedule} {b : Bool}

theorem first (a : Equipped x n b)
    (v : Writes (build s 0 (lane b) 1780) b)
    (e : ∀r>site n d,y r=frame x (enter s n d) r) :
    frame y (activeTime s n d) (site n d-1)=
      (y (site n d-1) ^^ (b && y (site n d))) := by
  have p (r : Int) (l : r>site n d) :
      y r=frame (frame x (base n d)) (start s (index d)) r :=
    (e r l).trans (agree a.1 _ _ (by omega))
  have u := congrArg Prod.snd (action (inside d) (a.2 d).1 v.2.2 p)
  rw [interval_length]
  change (pair (frame y (stop s (index d)-start s (index d))) (site n d)).2=_
  rw [u,Map.apply,v.1,v.2.1]
  cases b <;> simp [Plan.Packed.ones_bit,inside,pair]

theorem reset_pair (a : Pulse.Blank y 305) (t : Nat) :
    pair (frame y (t+periodAt n d)) (site n d-1)=pair (frame y t) (site n d-1) := by
  rw [pair,pair,pinned (n:=n) (d:=d) a t _ (by omega),
    pinned (n:=n) (d:=d) a t _ (by omega)]

theorem bridge {z : Row} {j : Int} {i : Nat} (l : i<2388)
    (a : History z j i (shifted (lane b)))
    (v : Copies (build g 0 (shifted (lane b)) 1780))
    (e : ∀r>j,y r=frame z (start g i) r) :
    pair (frame y (stop g i-start g i)) j=offset (bias g b i) (pair y j) := by
  rw [action l a v.2.2 e,Map.apply,v.1,v.2.1]
  simp [offset,bias]

theorem shifted_view (a : Equipped x n b)
    (e : ∀r>site n d-1,y r=frame x (leave s n d) r)
    (r : Int) (l : r>site n d-1) :
    frame y (transfer s n d) r =
      frame (frame x (base n d)) (nextStart s (index d)) r := by
  have w := Ruler.same (a:=site n d) (fun k z => e k (by omega)) (transfer s n d) r (by omega)
  rw [w,←Ruler.add,transfer,Nat.add_sub_of_le (Nat.le_of_lt (ordered s n d).2.2),layout,
    show stamp n d+periodAt n d+nextStart s (index d)=
      stamp n d+nextStart s (index d)+periodAt n d by omega,
    pinned a.1 _ _ (by omega),agree a.1 _ _ (by omega)]

theorem moved (a : Equipped x n b) (k : Joined s g (index d))
    (v : Copies (build g 0 (shifted (lane b)) 1780))
    (e : ∀r>site n d-1,y r=frame x (leave s n d) r) :
    pair (frame y (transfer s n d)) (site n d-1)=
      offset (bias g b (index d)) (pair y (site n d-1)) := by
  have f : Pulse.Blank y 305 := by
    intro r l
    rw [e r (by unfold site;omega)]
    exact silent a.1 _ _ l
  have p := (a.2 d).2
  obtain ⟨k₁,k₂⟩ := k
  by_cases h : stop s (index d)≤nextStart s (index d)
  · rw [Nat.min_eq_left h] at k₁
    rw [Nat.max_eq_right h] at k₂
    have u (r : Int) (l : r>site n d-1) :
        y r=frame (frame x (base n d)) (start g (index d)) r := by
      rw [k₁,e _ l,leave,agree a.1 _ _ (by omega)]
    have t : transfer s n d=stop g (index d)-start g (index d)+periodAt n d := by
      rw [transfer,layout,leave,k₁,k₂];omega
    rw [t,reset_pair f]
    exact bridge (inside d) p v u
  have h' := Nat.le_of_not_ge h
  rw [Nat.min_eq_right h'] at k₁
  rw [Nat.max_eq_left h'] at k₂
  have u (r : Int) (l : r>site n d-1) :
      frame y (transfer s n d) r=frame (frame x (base n d)) (start g (index d)) r := by
    rw [k₁]
    exact shifted_view a e _ l
  have c := bridge (inside d) p v u
  have t : transfer s n d+(stop g (index d)-start g (index d))=0+periodAt n d := by
    have m := (ordered s n d).2.2
    rw [layout,leave] at m
    rw [transfer,layout,leave,k₁,k₂];omega
  rw [←Ruler.add,t,reset_pair f,Ruler.origin] at c
  rw [c,offset,offset]
  exact (show ∀b : Bool,∀z : Pair,z=(z.1,z.2 ^^ b ^^ b) by
    rintro b ⟨x,y⟩
    cases b <;> cases y <;> rfl) _ _

end Rule30.TrackSpool.Quotient.Field.Chain
