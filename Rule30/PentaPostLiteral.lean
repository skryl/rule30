import Rule30.PentaPostResidue
import Rule30.PentaPostFollow

/-! The ordinary Queue literal allows arbitrary input words. Its
stationary readings on the input interval are themselves unrestricted
after the fixed gap and header. -/
namespace Rule30.Penta.Post.Literal
open Rotor.Front.Pair.Compass.Queue (data)
set_option Elab.async false
variable {n d k : Nat} {u v : List Bool} (c : CTS.Program)

def start (n : Nat) := n+(data c).length+1
def stop (n : Nat) := start c n+n
def Inside (w : List Bool) (d : Nat) := start c w.length≤d ∧ d<stop c w.length
def grow (w : List Bool) (k : Nat) := List.replicate k false ++ w

theorem bounds (n : Nat) : stop c n=2*n+(data c).length+1 := by
  unfold stop start;omega

theorem begins (e : d<u.length) : seed c u (-↑d)=false :=
  tail c u _ (by omega)

theorem middle (e : u.length<d) (l : d<stop c u.length) :
    seed c u (-↑d)=(u++data c)[2*u.length+(data c).length-d]'(by
      rw [List.length_append,bounds] at *;omega) := by
  rw [bounds] at l
  let i := 2*u.length+(data c).length-d
  have h : i+1<(TrackOrigin.tag c u).length := by
    simp only [TrackOrigin.tag,List.length_cons,List.length_append]
    unfold i;omega
  rw [seed,←offset_eq,Observer.row,TrackOrigin.literalRow,
    show -(d:Int)+offset c u.length=↑(i+1)+1 by unfold i offset;omega,
    TrackOrigin.tagBit c u _ h]
  rfl

theorem fixed (s : u.length=v.length) (h : d<start c u.length) :
    seed c u (-↑d)=seed c v (-↑d) := by
  rcases Nat.lt_trichotomy d u.length with e|e|e
  · rw [begins c e,begins c (by omega)]
  · rw [e,front,s,front]
  unfold start at h
  rw [middle c e (by rw [bounds];omega),middle c (by omega) (by rw [bounds];omega),
    List.getElem_append_right (by omega),List.getElem_append_right (by omega)]
  congr 1 <;> omega

theorem pushed (u : List Bool) (k : Nat) (h : d<stop c u.length) :
    seed c (grow u k) (-↑(d+k))=seed c u (-↑d) := by
  have w : (grow u k).length=k+u.length := by simp [grow]
  rcases Nat.lt_trichotomy d u.length with e|e|e
  · rw [begins c (by omega),begins c e]
  · rw [e,front,show u.length+k=(grow u k).length by omega,front]
  rw [middle c (by omega) (by rw [bounds] at *;omega),middle c e h]
  rw [bounds] at h
  simp only [grow,List.length_append,List.length_replicate,List.append_assoc]
  rw [List.getElem_append_right (by simp;omega)]
  congr 1 <;> simp <;> omega

theorem lifted (u : List Bool) (k t : Nat) (h : d<stop c u.length) :
    run (seed c (grow u k)) t (↑t-↑(d+k))=run (seed c u) t (↑t-↑d) := by
  suffices f : run (seed c (grow u k)) t (↑t-↑(d+k))=
      run (beyond (seed c u) k) t (↑t-↑(d+k)) by
    unfold beyond at f
    rw [TrackOrigin.shifted] at f
    simpa only [show (↑t-↑(d+k):Int)+k=↑t-d by omega] using f
  apply Buffer.cone
  intro i l _
  rw [beyond]
  by_cases g : 0<i+k
  · have a := clear c u _ g
    have z : -↑(grow u k).length<i := by simp [grow];omega
    exact (tail c _ _ z).trans a.symm
  let j := (-(i+k)).toNat
  have y : j<stop c u.length := by unfold j;omega
  have a := pushed c u k y
  rw [show -(↑(j+k):Int)=i by unfold j;omega,show -(j:Int)=i+k by unfold j;omega] at a
  exact a

end Rule30.Penta.Post.Literal
