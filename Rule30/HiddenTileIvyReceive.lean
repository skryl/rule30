import Rule30.HiddenTileIvySieve

/-! Recover an 18-bit packet and the whole specified row below
it. Only the branch at the moving marker remains variable. -/
namespace Rule30.HiddenTile.Ivy
open Willow (Slot)
open Ruler (frame)
open Fir (view)
open Packet (Has evolve)
open Routing.Op (LeftEq)
open Restart (under)

def Set (x : Row) (i : Slot) := Contact x i ∧ Strip x 0 242 face
def bottom (y : Row) := under clock 168 168 (view y (-168))

variable {x y : Row} {i : Slot} {t : Nat}

private theorem matchFace : ∀r : Fin 242,face.testBit r.val=calm.testBit r.val := by decide +kernel

theorem Set.pre (h : Set x i) (a : t≤wait i) :
    ∀j,0≤j → j<242 → frame x t j=frame (word calm) t j := by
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
    have e (q : Int) (p : 0≤q) (v : q<244) : frame x t q=frame (word calm) t q := by
      by_cases g : q<242
      · exact ih (by omega) _ p g
      have m := timing i
      let r := (q-242).toNat
      have z := same ⟨t,by omega⟩ ⟨r,by unfold r;omega⟩
      dsimp only at z
      rw [h.1.1 t (by omega) _ (by omega) v,show q=↑(242+r:Nat) by unfold r;omega,ideal,z]
      congr 1;omega
    rw [Ruler.add,Ruler.add (word calm),Rotor.tick,Rotor.tick,
      e _ (by omega) (by omega),e _ (by omega) (by omega),e _ (by omega) (by omega)]

theorem Set.waited (h : Set x i) : Has (frame x (wait i)) 0 (242+size i) (jam i) := by
  have g : Has (frame x (wait i)) 0 242 (evolve calm (wait i)) := by
    intro k l
    rw [h.pre (Nat.le_refl _) _ (by omega) (by omega),Int.zero_add,ideal]
  apply g.append
  rw [show (0:Int)+↑(242:Nat)=242 by decide]
  exact fun k l => (h.1.2 k l).symm

theorem Set.pairs (h : Set x i) (a : t<168) : Strip (frame x t) 0 2 (clock t) := by
  intro r l
  rw [Int.zero_add]
  have m := timing i
  by_cases b : t<wait i
  · rw [h.pre (by omega) _ (by omega) (by omega),ideal]
    exact before ⟨t,by omega⟩ ⟨r,l⟩
  obtain ⟨u,e⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt b)
  rw [e,Ruler.add,inspected h.waited (checked i) u r (by omega) l]
  exact boundary i ⟨u,by omega⟩ (by dsimp;omega) ⟨r,l⟩

theorem Set.exposed (h : Set x i) : Has (frame x 168) 0 18 (release i) := by
  have u := Stride.sound h.waited (checked i)
  intro k l
  rw [←(timing i).1,Ruler.add,frame,show (0:Int)+↑k+↑(Stride.elapsed (stride i))=
    0+↑(Stride.elapsed (stride i))+↑k by omega]
  exact u k l

theorem Set.lower (h : Set x i) (a : LeftEq x (bottom y)) : LeftEq (frame x 168) y := by
  have b := Restart.realized (x:=x) (t:=0) (d:=168) (j:=168) (c:=clock) (y:=view y (-168))
    (by intro r l;rw [run];exact a _ (by omega)) (by
      intro r l
      rw [Nat.zero_add,show (168:Int)-↑(168:Nat)-↑(0:Nat)=0 by decide]
      exact h.pairs l)
  intro j l
  rw [frame,←Nat.zero_add 168,b _ (by omega),view]
  congr 1;omega

end Rule30.HiddenTile.Ivy
