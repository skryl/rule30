import Rule30.HiddenTilePineRead
import Rule30.HiddenTilePineLift

/-! After locking the conjunction, release it as the sole input
to the next moving selector. Every cell strictly below that selector
is free to carry the remaining work. -/
namespace Rule30.HiddenTile.Pine
open Fir (tail Output deliver)
open Restart (under)
open Ruler (frame)
open Reed (history)

def field (t i : Nat) := Mast.west (t%14) i
def clock (t : Nat) :=
  if t<4320 then Birch.pair (field t (4320-t)) (field t (4319-t)) else 3

def source (s b : Bool) (y : Row) : Row := fun i =>
  if i< -4321 then under clock 0 4321 (tail 0 y) i else Mast.row (seed s b) i

def Ready (x : Row) (s b : Bool) (y : Row) :=
  ∀ i,i<4340 → x i=source s b y i

def Pulse (v : Nat → Row) (y : Row) :=
  (∀ i,i< -4321 → v 0 i=under clock 0 4321 (tail 0 y) i) ∧
  (∀ t,t<4321 → Strip (v t) (-4321+↑t) 2 (clock t)) ∧
  (∀ t,t<4321 → ∀ i,i<0 → v (t+1) i=step (v t) i)


variable {x y : Row} {a b c : Bool} {v w : Nat → Row}

theorem Pulse.enter (s : Pulse v y) : ∀ i,i<0 → v 4321 i=tail 0 y i := by
  let out := fun r : Nat => tail 0 y (0-↑r-1)
  have h (t u : Nat) (l : t+u=4321) : ∀ i : Nat,
      v t (-4321+↑t-↑i-1)=Restart.rewind clock t u out i := by
    induction t generalizing u with
    | zero =>
      intro i
      rw [s.1 _ (by omega),under,show u=4321 by omega,
        show ((0:Int)-↑(4321:Nat)-(-4321+↑(0:Nat)-↑i-1)-1).toNat=i by omega]
    | succ t ih =>
      intro i
      have q : Strip (frame (v t) 0) (-4321+↑t) 2 (clock t) := by
        rw [Ruler.origin];exact s.2.1 t (by omega)
      have f := Restart.recover (y:=Restart.rewind clock (t+1) u out) q
        (fun j => by rw [Ruler.origin];exact ih (u+1) (by omega) j) i
      rw [s.2.2 t (by omega) _ (by omega),
        show (-4321:Int)+↑(t+1)-↑i-1= -4321+↑t-↑i-1+↑(0+1:Nat) by omega]
      exact f
  intro i l
  have u := h 4321 0 rfl (-1-i).toNat
  rw [Restart.rewind] at u
  dsimp only [out] at u
  rwa [show (-4321:Int)+↑(4321:Nat)-↑(-1-i).toNat-1=i by omega,
    show (0:Int)-↑(-1-i).toNat-1=i by omega] at u

theorem Ready.agree (r : Ready x a b y) (t : Nat) (i : Int)
    (l : -4321+↑t≤i) (u : i+↑t<4340) :
    run x t i=run (Mast.row (seed a b)) t i := by
  apply light_cone
  intro j p q
  rw [r _ (by omega),source,if_neg (by omega)]

theorem establish (r : Ready x a b y) (g : Common w)
    (z : Mast.State c (w 4320) 8)
    (agree : ∀ (t:Nat) (i:Int),-4321+↑t≤i → i+↑t<4340 → v t i=w t i)
    (init : ∀ i,i< -4321 → v 0 i=x i)
    (low : ∀ t,t<4321 → ∀ i,i<0 → v (t+1) i=step (v t) i)
    (next : v 4321=run (v 4320) 1)
    (after : v 4323=run (v 4321) 2) :
    Output (v 4323) c y := by
  have h : Strip (v 4320) (-1) 9 (2*(Mast.fixed c 8%256)+1) := by
    intro i l
    rw [agree _ _ (by omega) (by omega),show 2=2^1 by decide,
      Nat.testBit_two_pow_mul_add _ (by decide)]
    by_cases p : i<1
    · rw [if_pos p,show i=0 by omega]
      exact (z.1 0).trans (by decide)
    have f := z.2
    simp only [Mast.member,Bool.and_eq_true,beq_iff_eq] at f
    rw [if_neg p,show 256=2^8 by decide,Nat.testBit_mod_two_pow,decide_eq_true (by omega),
      Bool.true_and,←f.1,Nat.testBit_mod_two_pow,
      decide_eq_true (by cases c <;> unfold Mast.base <;> split <;> omega),
      Bool.true_and,Center.word_bit _ _ (by cases c <;> change i-1<_ <;> simp [Mast.width] <;> omega),
      show (-1:Int)+↑i=0+↑(i-1:Nat) by omega]
  rw [after]
  apply deliver
  · apply Pulse.enter (v:=v)
    refine ⟨?_,?_,low⟩
    · intro i l
      rw [init _ l,r _ (by omega),source,if_pos l]
    intro t lt
    by_cases f : t<4320
    · intro i hi
      have lower (i : Nat) (p : i≤4320-t) : v t (-1-↑i)=field t i := by
        rw [agree _ _ (by omega) (by omega)]
        exact g _ i
      rw [clock,if_pos f]
      rcases show i=0 ∨ i=1 by omega with rfl|rfl
      · rw [show (-4321:Int)+↑t+↑(0:Nat)= -1-↑(4320-t:Nat) by omega,
          lower _ (by omega)]
        exact (show ∀ a b : Bool,a=(Birch.pair a b).testBit 0 by decide) _ _
      rw [show (-4321:Int)+↑t+↑(1:Nat)= -1-↑(4319-t:Nat) by omega,
        lower _ (by omega)]
      exact (show ∀ a b : Bool,b=(Birch.pair a b).testBit 1 by decide) _ _
    rw [clock,if_neg f,show t=4320 by omega]
    exact h.trim (by decide) (by cases c <;> decide +kernel)
  rw [next]
  have u := Strip.next (t:=0) (x:=v 4320) (j:= -1) (k:=9)
    (p:=2*(Mast.fixed c 8%256)+1) (by rw [Ruler.origin];exact h)
  intro i l
  have p := u.trim (m:=4) (q:=8*(!c).toNat) (by decide)
    (by cases c <;> decide +kernel) i l
  rwa [frame,show (-1:Int)+↑i+↑(0+1:Nat)=0+↑i by omega] at p


theorem Ready.output (r : Ready x a b y) : Output (run x 4323) (a && b) y :=
  establish r (stored a b).1 (stored a b).2 r.agree (fun _ _ => rfl)
    (fun _ _ _ _ => rfl) (run_add _ 4320 1) (run_add _ 4321 2)

theorem Ready.edited {k j : Nat} (r : Ready x a true y)
    (l : k≤4320) (e : Stored (history (Mast.row (seed a true)) k j) false) :
    Output (history x k j 4323) false y := by
  apply establish r e.1 e.2 _ _
    (fun t _ i s => Birch.editStep _ _ _ _ _ s)
    (Birch.editResume _ _ _ 4320 1 l) (Birch.editResume _ _ _ 4321 2 (by omega))
  · intro t i l h
    apply Birch.editCone
    intro j g q
    rw [r _ (by omega),source,if_neg (by omega)]
  intro i hi
  rw [history]
  split
  · rfl
  rw [show k=0 by omega,Nat.sub_self,run,Mast.altered,run,Mast.flip,if_neg (by omega)]

theorem Ready.writer (r : Ready x a true y) :
    Output (history x 6 72 4323) false y := r.edited (by decide) (Pine.writer a)

theorem Ready.child (r : Ready x a true y) :
    Output (history x 790 849 4323) false y := r.edited (by decide) (Pine.child a)

end Rule30.HiddenTile.Pine
