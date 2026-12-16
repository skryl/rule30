import Rule30.HiddenTileHollySixteenTenBoundary

/-! Recover a 38-bit packet and the whole specified row below
it. Only the branch at the moving marker remains variable. -/
namespace Rule30.HiddenTile.Holly.Home.Sixteen.Ten
open Ivy (word ideal)
open Ruler (frame)
open Fir (view)
open Rule30.Packet (Has evolve)
open Routing.Op (LeftEq)
open Restart (under)

def Set (x : Row) (i : State) := Contact x 1006 (key i) ∧ Strip x 0 1006 face
def bottom (y : Row) := under clock 804 804 (view y (-804))

variable {x y : Row} {i : State} {t : Nat}

private theorem matchFace : ∀r : Fin 1006,face.testBit r.val=calm.testBit r.val := by decide +kernel

theorem Set.pre (h : Set x i) (a : t≤waitFor i) :
    ∀j,0≤j → j<1006 → frame x t j=frame (word calm) t j := by
  induction t with
  | zero =>
    intro j l u
    rw [Ruler.origin,Ruler.origin,word,←show (↑j.toNat:Int)=j by omega]
    have v := h.2 j.toNat (by omega)
    rw [Int.zero_add] at v
    rw [v]
    exact matchFace ⟨j.toNat,by omega⟩
  | succ t ih =>
    intro j l u
    have e (q : Int) (p : 0≤q) (v : q<1008) : frame x t q=frame (word calm) t q := by
      by_cases g : q<1006
      · exact ih (by omega) _ p g
      have m := timing i
      let r := (q-1006).toNat
      have z := same ⟨t,by omega⟩ ⟨r,by unfold r;omega⟩
      dsimp only at z
      rw [h.1.1 t (by change t<waitFor i;omega) _ (by omega) v,show q=↑(1006+r:Nat) by unfold r;omega,ideal,z]
      congr 1;omega
    rw [Ruler.add,Ruler.add (word calm),Rotor.tick,Rotor.tick,
      e _ (by omega) (by omega),e _ (by omega) (by omega),e _ (by omega) (by omega)]

theorem Set.waited (h : Set x i) : Has (frame x (waitFor i)) 0 (1006+covers i) (jam i) := by
  have g : Has (frame x (waitFor i)) 0 1006 (evolve calm (waitFor i)) := by
    intro k l
    rw [h.pre (Nat.le_refl _) _ (by omega) (by omega),Int.zero_add,ideal]
  apply g.append
  rw [show (0:Int)+↑(1006:Nat)=1006 by decide]
  exact fun k l => (h.1.2 k l).symm

theorem Set.pairs (h : Set x i) (a : t<804) : Strip (frame x t) 0 2 (clock t) := by
  intro r l
  rw [Int.zero_add]
  have m := timing i
  by_cases b : t<waitFor i
  · rw [h.pre (by omega) _ (by omega) (by omega),ideal]
    exact before ⟨t,by omega⟩ ⟨r,l⟩
  obtain ⟨u,e⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt b)
  rw [e,Ruler.add,(verify (Home.Nine.Edge.begin h.waited) (checked i)).2 u (by omega) r l]
  exact boundary i ⟨u,by omega⟩ (by dsimp;omega) ⟨r,l⟩

theorem Set.exposed (h : Set x i) : Has (frame x 804) 0 38 (message i) := by
  rw [←(timing i).1,Ruler.add]
  exact (verify (Home.Nine.Edge.begin h.waited) (checked i)).1

theorem Set.lower (h : Set x i) (a : LeftEq x (bottom y)) : LeftEq (frame x 804) y := by
  have b := Restart.realized (x:=x) (t:=0) (d:=804) (j:=804) (c:=clock) (y:=view y (-804))
    (by intro r l;rw [run];exact a _ (by omega)) (by
      intro r l
      rw [Nat.zero_add,show (804:Int)-↑(804:Nat)-↑(0:Nat)=0 by decide]
      exact h.pairs l)
  intro j l
  rw [frame,←Nat.zero_add 804,b _ (by omega),view]
  congr 1;omega

end Rule30.HiddenTile.Holly.Home.Sixteen.Ten
