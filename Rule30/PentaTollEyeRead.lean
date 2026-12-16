import Rule30.PentaTollEyeAfter

/-! The two moving west columns agree throughout the new
reception. The eastern sample may take either value, and all
cells beyond it are unrestricted. -/
namespace Rule30.Penta.Toll.Eye
open Rule30.HiddenTile
open Holly.Home (wait cover)
open Ivy (word ideal)
open Fir (view)
open Rule30.Packet (Has evolve)
open Routing.Op (LeftEq)
open Restart (under)
open Rotor.Front.Pair.Compass (bit)
set_option Elab.async false

structure Set (x : Row) (q : Bool) : Prop where
  early : ∀t,t<wait (delay q) → ∀j,312≤j → j<314 →
    Ruler.frame x t j=bit (93+11*↑t+(j-312))
  seen : Strip (Ruler.frame x (wait (delay q))) 312
    (Holly.Home.size (delay q)) (cover (delay q))
  face : Strip x 0 312 Eye.face

def bottom (y : Row) := under clock 236 236 (view y (-236))
def pick (x : Row) := Ruler.frame x 87 279
variable {x y : Row} {q : Bool} {t : Nat}

private theorem matchFace : ∀r : Fin 312,face.testBit r.val=calm.testBit r.val := by decide +kernel

theorem Set.pre (h : Set x q) (a : t≤wait (delay q)) :
    ∀j,0≤j → j<312 → Ruler.frame x t j=Ruler.frame (word calm) t j := by
  induction t with
  | zero =>
    intro j l u
    rw [Ruler.origin,Ruler.origin,word,←show (↑j.toNat:Int)=j by omega]
    have v := h.face j.toNat (by omega)
    rw [Int.zero_add] at v
    rw [v]
    exact matchFace ⟨j.toNat,by omega⟩
  | succ t ih =>
    intro j l u
    have e (s : Int) (p : 0≤s) (v : s<314) : Ruler.frame x t s=Ruler.frame (word calm) t s := by
      by_cases g : s<312
      · exact ih (by omega) _ p g
      have m := schedule q
      let r := (s-312).toNat
      have z := same ⟨t,by omega⟩ ⟨r,by unfold r;omega⟩
      dsimp only at z
      rw [h.early t (by omega) _ (by omega) v,show s=↑(312+r:Nat) by unfold r;omega,ideal,z]
      congr 1;omega
    rw [Ruler.add,Ruler.add (word calm),Rotor.tick,Rotor.tick,
      e _ (by omega) (by omega),e _ (by omega) (by omega),e _ (by omega) (by omega)]

theorem Set.waited (h : Set x q) : Has (Ruler.frame x (wait (delay q))) 0 (312+Holly.Home.size (delay q)) (jam q) := by
  have g : Has (Ruler.frame x (wait (delay q))) 0 312 (evolve calm (wait (delay q))) := by
    intro k l
    rw [h.pre (Nat.le_refl _) _ (by omega) (by omega),Int.zero_add,ideal]
  apply g.append
  rw [show (0:Int)+↑(312:Nat)=312 by decide]
  exact fun k l => (h.seen k l).symm

theorem Set.reads (h : Set x q) :
    Has (Ruler.frame x 87) 0 280 (product q (pick x)) := by
  have a : Has (Ruler.frame x 87) 0 279 (center q) := by
    rw [←(schedule q).1,Ruler.add]
    exact (reach (Holly.Home.Nine.Edge.begin h.waited) (prior q)).1
  apply a.append (m:=1)
  intro i l
  rw [show i=0 by omega,pick]
  rw [show (0:Int)+↑(279:Nat)+↑(0:Nat)=279 by decide]
  cases g : Ruler.frame x 87 279 <;> rfl

theorem Set.pairs (h : Set x q) (a : t<236) : Strip (Ruler.frame x t) 0 2 (clock t) := by
  intro r l
  rw [Int.zero_add]
  have m := schedule q
  by_cases b : t<wait (delay q)
  · rw [h.pre (by omega) _ (by omega) (by omega),ideal]
    exact before ⟨t,by omega⟩ ⟨r,l⟩
  by_cases c : t<87
  · obtain ⟨u,e⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt b)
    rw [e,Ruler.add,(reach (Holly.Home.Nine.Edge.begin h.waited) (prior q)).2 u (by omega) r l]
    exact boundary q ⟨u,by omega⟩ (by dsimp;omega) ⟨r,l⟩
  obtain ⟨u,e⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt c)
  rw [e,Ruler.add,((Holly.Home.Nine.Edge.begin h.reads).advance (post q (pick x))).2 u (by omega) r l]
  exact later q _ ⟨u,by omega⟩ ⟨r,l⟩

theorem Set.exposed (h : Set x q) : Has (Ruler.frame x 236) 0 24 (message q (pick x)) := by
  rw [show 236=87+149 by decide,Ruler.add]
  exact ((Holly.Home.Nine.Edge.begin h.reads).advance (post q (pick x))).1

theorem Set.lower (h : Set x q) (a : LeftEq x (bottom y)) : LeftEq (Ruler.frame x 236) y := by
  have b := Restart.realized (x:=x) (t:=0) (d:=236) (j:=236) (c:=clock) (y:=view y (-236))
    (by intro r l;rw [run];exact a _ (by omega)) (by
      intro r l
      rw [Nat.zero_add,show (236:Int)-↑(236:Nat)-↑(0:Nat)=0 by decide]
      exact h.pairs l)
  intro j l
  rw [Ruler.frame,←Nat.zero_add 236,b _ (by omega),view]
  congr 1;omega

end Rule30.Penta.Toll.Eye
