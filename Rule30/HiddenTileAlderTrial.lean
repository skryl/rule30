import Rule30.HiddenTileAlderLoad

/-! Ordinary Queue launches and intervention runs share the
entire lower clock. The generated mark supplies the eastern bit
of the final comparison. -/
namespace Rule30.HiddenTile.Alder
open Birch (field Common)
open Restart (gap Matches)
open Reed (history)

def Trial (v : Nat → Row) (y : Row) (b d : Bool) :=
  (∀ t,t<4849 → ¬detector.fires (v t)) ∧
  Released (v 4849) d y ∧ Gate (v 4849) b d ∧
  ∀ u,v (4849+u)=run (v 4849) u

variable {x y : Row} {a b c d : Bool} {v w : Nat → Row}

theorem Trial.next (s : Trial v y b d) : Matches (v period) y 5000 := by
  rw [period,s.2.2.2]
  exact s.2.1.next

theorem Trial.report (s : Trial v y b d) (f : Warm y) (t : Nat) (l : t<period) :
    detector.fires (v t) ↔ t=4852 ∧ b≠d := by
  by_cases g : t<4849
  · exact iff_of_false (s.1 _ g) (by omega)
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt g)
  rw [s.2.2.2]
  by_cases h : u<9
  · rw [s.2.2.1.report h]
    exact and_congr_left (fun _ => by omega)
  exact iff_of_false (s.2.1.quiet f u (by omega) (by unfold period at l;omega)) (by omega)

theorem establish (r : Ready x a b d y) (g : Common w)
    (z : Mast.State c (w 4849) 8)
    (agree : ∀ (t:Nat) (i:Int),-4850+↑t≤i → i+↑t<4989 → v t i=w t i)
    (init : ∀ i,i< -4850 → v 0 i=x i)
    (low : ∀ t,t<4849 → ∀ i,i< -1 → v (t+1) i=step (v t) i)
    (close : v 4849=run (v 4846) 3)
    (after : ∀ u,v (4849+u)=run (v 4849) u) :
    Trial v y c d := by
  have lower (t : Nat) (l : t<4849) (i : Nat) (h : i≤4849-t) :
      v t (-1-↑i)=field t i := by
    rw [agree _ _ (by omega) (by omega),g]
  have e : Released (v 4849) d y := by
    apply Safe.enter (v:=v)
    refine ⟨?_,?_,low⟩
    · intro i l
      rw [init _ l,r _ (by omega),plant,if_pos l]
    intro t l i hi
    rw [pulse]
    rcases show i=0 ∨ i=1 by omega with rfl|rfl
    · rw [show (-4850:Int)+↑t+↑(0:Nat)= -1-↑(4849-t:Nat) by omega,
        lower t l _ (by omega)]
      exact (show ∀ a b : Bool,a=(Birch.pair a b).testBit 0 by decide) _ _
    rw [show (-4850:Int)+↑t+↑(1:Nat)= -1-↑(4848-t:Nat) by omega,
      lower t l _ (by omega)]
    exact (show ∀ a b : Bool,b=(Birch.pair a b).testBit 1 by decide) _ _
  have m : v 4849 (-5)=true := by
    rw [e _ (by decide),mouth,if_neg (by decide),if_neg (by decide),if_neg (by decide)]
    decide
  refine ⟨fun _ l => before lower m close l,e,e.gate ?_,after⟩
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

theorem readyState {n : Nat} (h : Mast.Stored b (v 4225) n)
    (l : n≤624) (p : n%14=0) (g : v 4849=run (v 4225) 624) :
    Mast.State b (v 4849) 8 := by
  have z := h.2.after (624-n)
  rw [←run_add,show n+(624-n)=624 by omega,show (624-n)%14=8 by omega,←g] at z
  exact z

theorem Ready.trial (r : Ready x a b d y) : Trial (run x) y b d := by
  apply establish r (Birch.ordinary a b) _ r.agree (fun _ _ => rfl)
    (fun _ _ _ _ => rfl) (run_add _ 4846 3) (run_add _ 4849)
  exact readyState (v:=run (Reed.start a b)) (n:=Reed.delay a b)
    (Reed.stored a b).2 (by cases a <;> cases b <;> decide)
    (by cases a <;> cases b <;> decide) (run_add _ 4225 624)

theorem Ready.edited {k j n : Nat} (r : Ready x a true d y)
    (l : k≤4225) (h : Reed.veto a (Reed.seed a true) k j n=true)
    (u : n≤624) (p : n%14=0) : Trial (history x k j) y false d := by
  have z := Birch.edited l h (Birch.ordinary a true)
  have m := (Reed.erased_of_veto l h).2
  apply establish r z (readyState (v:=history (Reed.start a true) k j)
    m u p (Birch.editResume _ _ _ 4225 624 l)) (r.editAgree k j) _
    (fun t _ i s => Birch.editStep _ _ _ _ _ (by omega))
    (Birch.editResume _ _ _ 4846 3 (by omega))
    (fun t => Birch.editResume _ _ _ _ t (by omega))
  intro i hi
  rw [history]
  split
  · rfl
  rw [show k=0 by omega,Nat.sub_self,run,Mast.altered,run,Mast.flip,if_neg (by omega)]

theorem Ready.writer (r : Ready x a true d y) :
    Trial (history x (Mast.writing a) (Mast.site a)) y false d :=
  r.edited (by cases a <;> decide) (Reed.writerCheck a)
    (by cases a <;> decide) (by cases a <;> decide)

theorem Ready.child (r : Ready x a true d y) :
    Trial (history x (Mast.reading a) 849) y false d :=
  r.edited (by cases a <;> decide) (Reed.childCheck a)
    (by cases a <;> decide) (by cases a <;> decide)

end Rule30.HiddenTile.Alder
