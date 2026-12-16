import Rule30.ForwardLoomCycleLivePlan

namespace Rule30.ForwardLoom.Cycle.Live
open Seam
open Watched.Control (Rail build)

def wall : Period := ⟨List.ofFn fun i : Fin 8370 => supply (20+i.val),by rw [List.length_ofFn];exact Nat.zero_lt_succ _⟩
def boundary (n : Nat) : Int := 1-↑(Live.size n)
def listing (w : Word) : Word :=
  List.ofFn fun i : Fin (Live.size (w.length+1)+10) =>
    Live.input w (Live.boundary (w.length+1)+i.val)

def code : Encoding where
  left := wall
  right := ⟨[false],by decide⟩
  start w := Live.boundary (w.length+1)
  data := listing

theorem wallRead (n j : Nat) (g : Live.size n≤j) :
    wall.read (j-Live.size n)=supply j := by
  simp only [wall,Period.read,List.get_eq_getElem,List.getElem_ofFn,List.length_ofFn]
  let a := j-Live.size n
  have h : 20+a%8370+8370*(n+a/8370)=j := by
    unfold a Live.size at *
    omega
  have f := around 0 (20+a%8370) (n+a/8370) (by omega)
  rw [h] at f
  exact f.symm

theorem installed (w : Word) : Live.code.row w=Live.input w := by
  let n := w.length+1
  rw [Live.code]
  funext i
  rw [Encoding.row]
  dsimp only
  by_cases l : i<Live.boundary n
  · rw [if_pos l]
    obtain ⟨j,rfl⟩ : ∃j : Nat,i= -↑j := ⟨(-i).toNat,by unfold Live.boundary at l;omega⟩
    have g : Live.size n≤j := by unfold Live.boundary at l;omega
    rw [show (Live.boundary (w.length+1)- -↑j-1).toNat=j-Live.size n by
      change (Live.boundary n- -↑j-1).toNat=_;unfold Live.boundary;omega,wallRead n j g,
      Live.input,Live.scan,Watched.Control.left,fixed _ _ _ g]
  rw [if_neg l]
  by_cases e : (i-Live.boundary n).toNat<(listing w).length
  · rw [dif_pos e]
    simp only [listing,List.get_eq_getElem,List.getElem_ofFn]
    rw [show Live.boundary (w.length+1)+↑(i-Live.boundary (w.length+1)).toNat=i by
      change Live.boundary n+↑(i-Live.boundary n).toNat=i;omega]
  rw [dif_neg e]
  simp only [listing,List.length_ofFn] at e
  change ¬(i-Live.boundary n).toNat<Live.size n+10 at e
  unfold Live.boundary at e
  obtain ⟨j,rfl⟩ : ∃j : Nat,i=1+↑j := ⟨(i-1).toNat,by omega⟩
  have h : Cycle.initial<2^j := Nat.lt_of_lt_of_le (show Cycle.initial<2^10 by decide)
    (Nat.pow_le_pow_right (by decide) (by omega))
  rw [Live.input,Live.scan,Watched.Control.right,Nat.testBit_lt_two_pow h]
  simp [Period.read]

end Rule30.ForwardLoom.Cycle.Live
