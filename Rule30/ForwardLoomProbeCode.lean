import Rule30.ForwardLoomProbeTail

/-! Uniform finite patches, with arbitrary comparison words
and a common period-two left end. -/
namespace Rule30.ForwardLoom.Probe
open Watched.Control (Rail Code build)

def boundary (n : Nat) : Int := 1-4*↑n
def listing (p : Rail) (n x : Nat) : Bits :=
  List.ofFn fun i : Fin (4*n+x.log2+1) => build p x (boundary n+i.val)

def wall : Period := ⟨[true,false],by decide⟩

def install (p : Code Rail) (n x : Code Nat) : Encoding where
  left := wall
  right := ⟨[false],by decide⟩
  start w := boundary (n w)
  data w := listing (p w) (n w) (x w)

theorem wall_read (n : Nat) : wall.read n=endClock n := by
  simp [wall,Period.read,endClock]
  rcases show n%2=0 ∨ n%2=1 by omega with e|e <;> simp [e]

theorem encoded (p : Code Rail) (n x : Code Nat) (w : Bits) (g : Fixed (p w) (4*n w)) :
    (install p n x).row w=build (p w) (x w) := by
  funext i
  rw [Encoding.row]
  by_cases lt : i<boundary (n w)
  · rw [if_pos (show i<(install p n x).start w from lt)]
    obtain ⟨j,rfl⟩ : ∃j : Nat,i= -↑j := by
      unfold boundary at lt
      exact ⟨(-i).toNat,by omega⟩
    change wall.read (boundary (n w)- -↑j-1).toNat=_
    rw [Watched.Control.left,wall_read,g j (by unfold boundary at lt;omega)]
    unfold endClock boundary
    simp only [decide_eq_decide]
    unfold boundary at lt;omega
  rw [if_neg (show ¬i<(install p n x).start w from lt)]
  dsimp only [install]
  by_cases b : (i-boundary (n w)).toNat<(listing (p w) (n w) (x w)).length
  · rw [dif_pos b]
    simp only [listing,List.get_eq_getElem,List.getElem_ofFn,
      show boundary (n w)+↑(i-boundary (n w)).toNat=i by omega]
  rw [dif_neg b]
  simp only [listing,List.length_ofFn] at b
  unfold boundary at b
  obtain ⟨j,rfl⟩ : ∃j : Nat,i=1+↑j := ⟨(i-1).toNat,by omega⟩
  rw [Watched.Control.right,Watched.short _ _ (by omega)]
  simp [Period.read]

end Rule30.ForwardLoom.Probe
