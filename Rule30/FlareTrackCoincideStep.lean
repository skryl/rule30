import Rule30.FlareTrackCoincide

/-! An ordinary eleven-tick transition rearms or starts a two-tick release. Both phases are silent during release. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Coincide
open Center (word_bit)
open Center.Reverse (word short crop)
open Center.Masks (pre pre_bit zeroes zeroes_bit full full_bit)
set_option Elab.async false
variable {x : Row} {m t i n z : Nat} {b : Bool}

def siteAt (m : Nat) : Int := 120+143*↑m

def Armed (x : Row) (m : Nat) := Band x (siteAt m) 15 16 ready

def Launched (x : Row) (m : Nat) :=
  Base x (siteAt m) 93 ∧ x (siteAt m)=false ∧ x (siteAt m+1)=true

def sample (t : Nat) (x : Row) (m : Nat) :=
  (slot t).testBit (word x (siteAt m) 16)

def state (x : Row) (m t : Nat) (b : Bool) :=
  Band x (siteAt m) (clock t) 16 (table (11-t) b)

private theorem transition (e : z<2^16) (a : (table (n+1) b).testBit z=true) :
    Fixed 16 (clock (10-n)) (2^z) (table n (b && (slot (10-n)).testBit z)) := by
  unfold Fixed
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases q : z=i
  · subst i
    simp only [Nat.testBit_and,Nat.testBit_two_pow,decide_true,Bool.true_and]
    cases b <;> cases f : (slot (10-n)).testBit z <;>
      simp only [table,sets,Bool.false_eq_true,if_false,if_true,Nat.testBit_and,Nat.testBit_or,
        Nat.testBit_xor,full_bit,decide_eq_true e,f,Bool.true_and,Bool.false_and,
        Bool.false_or,Bool.or_false,Bool.true_xor,Bool.not_true,Bool.not_false] at a ⊢ <;> exact a
  simp [Nat.testBit_two_pow,q]

theorem advance (h : state x m t b) (u : t<11) :
    state (Rule30.step x) m (t+1) (b && sample t x m) := by
  rw [state,show 11-t=10-t+1 by omega] at h
  have g : Band x (siteAt m) (clock t) 16 (2^word x (siteAt m) 16) :=
    ⟨h.1,by simp [Nat.testBit_two_pow]⟩
  have f := transition (short ..) h.2
  rw [show 10-(10-t)=t by omega] at f
  have d := g.next (fixed (by decide) f)
  rw [show back false=0 by decide,Int.sub_zero,Int.sub_zero] at d
  rw [state,show 11-(t+1)=10-t by omega]
  exact d.phase (by unfold clock;omega)

def seen (x : Row) (m : Nat) : Nat → Bool
  | 0 => true
  | t+1 => seen x m t && sample t (run x t) m

theorem reached (h : Armed x m) (b : t≤11) : state (run x t) m t (seen x m t) := by
  induction t with
  | zero =>
    have v := congrArg (fun n : Nat => n.testBit (word x (siteAt m) 16)) closed
    dsimp at v
    rw [Nat.testBit_and,h.2,Bool.true_and] at v
    exact ⟨h.1,v⟩
  | succ t ih => exact advance (ih (by omega)) (by omega)

theorem quiet (h : Armed x m) (b : t<11) : ¬lit (run x t) :=
  (reached h (by omega : t≤11)).1.quiet (by unfold siteAt;omega) (by unfold siteAt clock;omega)

theorem rearmed (h : Armed x m) (e : seen x m 11=false) : Armed (run x 11) m := by
  have v := reached h (by decide : 11≤11)
  rw [e] at v
  exact Band.phase v (by unfold clock;decide)


private theorem forward {p : Int} {a : Nat} (u : Band x (siteAt m) p 16 (pre 16 true a))
    (e : bit (p-1)=true) : Band (Rule30.step x) (siteAt m) (p+39) 16 a := by
  refine ⟨?_,?_⟩
  · have s := u.1.next (d:=false) (.inr (.inl e))
    rwa [show back false=0 by decide,Int.sub_zero,Int.sub_zero] at s
  have b := Center.Masks.word_next x (siteAt m-1) 16
  rw [Int.sub_add_cancel,u.1 _ (by omega),show p+(siteAt m-1-siteAt m)=p-1 by omega,e] at b
  rw [b]
  exact pre_bit _ _ (short ..) (by rw [crop];exact u.2)

theorem released (h : Armed x m) (e : seen x m 11=true) :
    Launched (run x 13) m ∧ ∀t<13,¬lit (run x t) := by
  have v := reached h (by decide : 11≤11)
  rw [e] at v
  have p : Band (run x 11) (siteAt m) 15 16 terminal :=
    Band.phase v (by unfold clock;decide)
  have q : Band (run x 12) (siteAt m) 54 16 (pre 16 true releasedWord) :=
    forward p (by decide)
  have r : Band (run x 13) (siteAt m) 93 16 releasedWord := forward q (by decide)
  refine ⟨⟨r.1,?_⟩,?_⟩
  · have f := r.2
    have l := short (run x 13) (siteAt m) 16
    rw [releasedWord,Nat.testBit_and,Nat.testBit_xor,full_bit,decide_eq_true l,
      zeroes_bit (by decide) l,zeroes_bit (by decide) l,word_bit _ _ (by decide),
      word_bit _ _ (by decide),Int.natCast_zero,Int.add_zero,Int.natCast_one] at f
    simpa using f
  intro t u
  rcases (by omega : t<11 ∨ t=11 ∨ t=12) with b|rfl|rfl
  · exact quiet h b
  · exact p.1.quiet (by unfold siteAt;omega) (by unfold siteAt;omega)
  exact q.1.quiet (by unfold siteAt;omega) (by unfold siteAt;omega)

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Coincide
