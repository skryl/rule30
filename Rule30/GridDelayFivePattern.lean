import Rule30.GridDelayFiveChoice

/-!
The exact row eight ticks before the five-cell seed has a period-six
western tail. This is a reference for identifying a pattern. It is
never used to initialize the five-cell experiment. An unbounded
prefix of its tail regenerates on that experiment before deep carries.
-/
namespace Rule30.Grid.DelayWord.Five
open Ruler (frame)
open HiddenTile (Strip)

def stripe : Row := fun i => decide (i%6=2)
def prior : Row := fun i =>
  if i< -20 then stripe i else (0xfb7cbd4104104:Nat).testBit (i+48).toNat

theorem prior_blank (i : Int) (l : 3<i) : prior i=false := by
  rw [prior,if_neg (by omega)]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show 0xfb7cbd4104104<2^52 by decide)
    (Nat.pow_le_pow_right (by decide) (by omega)))

theorem prior_strip : Strip prior (-48) (52+2*8) 0xfb7cbd4104104 := by
  have z : ∀ n : Fin 68,prior (-48+↑n.val)=(0xfb7cbd4104104:Nat).testBit n.val :=
    by decide +kernel
  exact fun i l => z ⟨i,l⟩

theorem central (i : Int) (l : -48≤i) (u : i≤3) : frame prior 8 i=seed i := by
  have z : ∀ n : Fin 52,
    (Receiver.evolved 8 0xfb7cbd4104104).testBit n.val=seed (-48+↑n.val) := by decide +kernel
  let m := (i+48).toNat
  have f := ((Receiver.cone prior_strip 8) m (by unfold m;omega)).trans
    (z ⟨m,by unfold m;omega⟩)
  rw [show (-48:Int)+↑m=i by unfold m;omega] at f
  exact f

theorem prior_reset : frame prior 8=seed := by
  funext i
  by_cases h : 3<i
  · exact (Pulse.front (show Pulse.Blank prior 3 from prior_blank) _ _ h).trans
      (start.2 _ h).symm
  by_cases l : -48≤i
  · exact central i l (by omega)
  let j := -48+i%6
  have a : -48≤j ∧ j≤-43 := by unfold j;omega
  have b : frame prior 8 i=frame prior 8 j := by
    let z : Row := fun r => prior (r-i+j)
    have e : frame prior 8 i=frame z 8 i := by
      apply light_cone
      intro r p q
      unfold z
      rw [prior,if_pos (by omega),prior,if_pos (by omega),stripe,stripe,
        show (r-i+j)%6=r%6 by unfold j;omega]
    rw [e]
    have f (t : Nat) (r : Int) : frame z t r=frame prior t (r-i+j) := by
      induction t generalizing r with
      | zero => rw [Ruler.origin,Ruler.origin]
      | succ t ih =>
        rw [HiddenTile.advance,HiddenTile.advance,ih,ih,ih,
          show r+1-i+j=r-i+j+1 by omega,show r+2-i+j=r-i+j+2 by omega]
    rw [f,show i-i+j=j by omega]
  rw [b,central j a.1 (by omega),edge.2 j (by omega),edge.2 i (by omega)]

theorem header (t : Nat) (h : mark (frame seed t)) (i : Int) (l : -1≤i) :
    frame seed t i=seed i := by
  have g := (marker _).mp h
  let m := t/8
  have a : t=8*m := by unfold m;omega
  rw [a]
  by_cases u : 3<i
  · exact ((forever _).2 _ u).trans (start.2 _ u).symm
  let n := (i+13).toNat
  have b : 12≤n ∧ n<17 := by unfold n;omega
  have w : ∀ a b d e,∀ j : Fin 17,12≤j.val →
      (pack ⟨a,b,d,e⟩).testBit j.val=(pack zero).testBit j.val :=
    by decide +kernel
  have z := ((forever m).1 n b.2).trans
    ((w (phase m).a (phase m).b (phase m).d (phase m).e ⟨n,b.2⟩ b.1).trans
      (start.1 n b.2).symm)
  rw [show (-13:Int)+↑n=i by unfold n;omega] at z
  exact z

def upcoming (x : Row) (i : Int) := mark x ∧ i< -1 ∧ Rightmost x prior i

theorem prediction (t : Nat) (i : Int) :
    upcoming (frame seed t) i ↔ active (frame seed (t+8)) i := by
  constructor
  · rintro ⟨a,b,h⟩
    have g := Ruler.front h 8
    rw [←Ruler.add,prior_reset] at g
    have f := g.1
    rw [edge.2 i b] at f
    refine ⟨⟨(marker _).mpr (by have := (marker _).mp a;omega),?_⟩,b,?_⟩
    · intro r l u
      exact (g.2 r l).trans (edge.2 r u)
    exact (show ∀ c : Bool,c≠false → c=true by decide) _ f
  intro h
  have a : mark (frame seed t) :=
    (marker _).mpr (by have := (marker _).mp h.1.1;omega)
  have g : Rightmost (frame seed (t+8)) seed i := by
    refine ⟨by rw [h.2.2,edge.2 _ h.2.1];decide,?_⟩
    intro r l
    by_cases u : r< -1
    · exact (h.1.2 r l u).trans (edge.2 r u).symm
    exact header _ h.1.1 _ (by omega)
  have ne : frame seed t≠prior := by
    intro e
    rw [Ruler.add,e,prior_reset] at g
    exact g.1 rfl
  obtain ⟨j,v⟩ := exists_rightmost (r:=3) ne
    (fun r l => (header t a r (by omega)).trans ((start.2 _ l).trans (prior_blank _ l).symm))
  have e := Ruler.front v 8
  rw [←Ruler.add,prior_reset] at e
  exact ⟨a,h.2.1,(e.unique g) ▸ v⟩

end Rule30.Grid.DelayWord.Five
