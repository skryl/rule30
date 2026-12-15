import Rule30.HiddenTileFirCore

/-! Just before release the stored state has a common low pair.
One tick later there are three zeros and the complemented selector.
After two more ticks the selector has its original polarity. -/
namespace Rule30.HiddenTile.Fir
open Birch (field Common)
open Reed (history)
open Ruler (frame)

variable {x y : Row} {a b c : Bool} {v w : Nat → Row}

theorem establish (r : Ready x a b y) (g : Common w)
    (z : Mast.State c (w 4849) 8)
    (agree : ∀ (t:Nat) (i:Int),-4850+↑t≤i → i+↑t<4989 → v t i=w t i)
    (init : ∀ i,i< -4850 → v 0 i=x i)
    (low : ∀ t,t<4850 → ∀ i,i<0 → v (t+1) i=step (v t) i)
    (next : v 4850=run (v 4849) 1)
    (after : v 4852=run (v 4850) 2) :
    Output (v 4852) c y := by
  have h : Strip (v 4849) (-1) 9 (2*(Mast.fixed c 8%256)+1) := by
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
    by_cases f : t<4849
    · intro i hi
      have lower (i : Nat) (p : i≤4849-t) : v t (-1-↑i)=field t i := by
        rw [agree _ _ (by omega) (by omega),g]
      rw [clock,if_pos f,Alder.pulse]
      rcases show i=0 ∨ i=1 by omega with rfl|rfl
      · rw [show (-4850:Int)+↑t+↑(0:Nat)= -1-↑(4849-t:Nat) by omega,
          lower _ (by omega)]
        exact (show ∀ a b : Bool,a=(Birch.pair a b).testBit 0 by decide) _ _
      rw [show (-4850:Int)+↑t+↑(1:Nat)= -1-↑(4848-t:Nat) by omega,
        lower _ (by omega)]
      exact (show ∀ a b : Bool,b=(Birch.pair a b).testBit 1 by decide) _ _
    rw [clock,if_neg f,show t=4849 by omega]
    exact h.trim (by decide) (by cases c <;> decide +kernel)
  rw [next]
  have u := Strip.next (t:=0) (x:=v 4849) (j:= -1) (k:=9)
    (p:=2*(Mast.fixed c 8%256)+1) (by rw [Ruler.origin];exact h)
  intro i l
  have p := u.trim (m:=4) (q:=8*(!c).toNat) (by decide)
    (by cases c <;> decide +kernel) i l
  rwa [frame,show (-1:Int)+↑i+↑(0+1:Nat)=0+↑i by omega] at p

theorem Ready.output (r : Ready x a b y) : Output (run x 4852) b y := by
  apply establish r (Birch.ordinary a b) _ r.agree (fun _ _ => rfl)
    (fun _ _ _ _ => rfl) (run_add _ 4849 1) (run_add _ 4850 2)
  exact Alder.readyState (v:=run (Reed.start a b)) (n:=Reed.delay a b)
    (Reed.stored a b).2 (by cases a <;> cases b <;> decide)
    (by cases a <;> cases b <;> decide) (run_add _ 4225 624)

theorem Ready.edited {k j n : Nat} (r : Ready x a true y)
    (l : k≤4225) (h : Reed.veto a (Reed.seed a true) k j n=true)
    (u : n≤624) (p : n%14=0) : Output (history x k j 4852) false y := by
  have z := Birch.edited l h (Birch.ordinary a true)
  have m := (Reed.erased_of_veto l h).2
  apply establish r z (Alder.readyState (v:=history (Reed.start a true) k j)
    m u p (Birch.editResume _ _ _ 4225 624 l)) _ _
    (fun t _ i s => Birch.editStep _ _ _ _ _ s)
    (Birch.editResume _ _ _ 4849 1 (by omega)) (Birch.editResume _ _ _ 4850 2 (by omega))
  · intro t i l h
    apply Birch.editCone
    intro j g q
    rw [r _ (by omega),source,if_neg (by omega)]
    rfl
  intro i hi
  rw [history]
  split
  · rfl
  rw [show k=0 by omega,Nat.sub_self,run,Mast.altered,run,Mast.flip,if_neg (by omega)]

theorem Ready.writer (r : Ready x a true y) :
    Output (history x (Mast.writing a) (Mast.site a) 4852) false y :=
  r.edited (by cases a <;> decide) (Reed.writerCheck a)
    (by cases a <;> decide) (by cases a <;> decide)

theorem Ready.child (r : Ready x a true y) :
    Output (history x (Mast.reading a) 849 4852) false y :=
  r.edited (by cases a <;> decide) (Reed.childCheck a)
    (by cases a <;> decide) (by cases a <;> decide)

end Rule30.HiddenTile.Fir
