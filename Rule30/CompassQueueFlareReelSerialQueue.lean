import Rule30.CompassQueueFlareReelSerialReader

/-!
At each designated edit only the second letter of the current generated pair can change.
The previous ordinary step would have produced 00 followed by the same tail. The next
contact exposes the edited bit as the head and the ordinary program acts on it.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Reel.Serial

open Rule30.Quick.Stop.Free.Port.Cadence
open Mill (trace First double splice slide slideRun slideWord)
open Mill.Socket (bare clock Quiet Hit)
open Drift.Scan (yes date)
open Spool (first_step first_zero second_step second_zero)
open Center (word_bit)
open Center.Reverse (word short)
set_option Elab.async false

variable {v : Word} {n i j t m k s p : Nat} {x : Int} {b : Bool}

def tail (v : Word) (i : Nat) :=
  written (blank (v.length-i-1)) ++ emitted (v.take i)

theorem loaded_part (_l : i<v.length) (a : v.length+i≤p+1) :
    (present v p).take i=v.take i := by
  apply List.ext_getElem
  · simp [size]
  intro j y z
  have d : j<i := by rw [List.length_take] at z;omega
  rw [List.getElem_take,List.getElem_take]
  simp only [present,List.getElem_ofFn,decide_eq_true (by omega : v.length+j≤p),Bool.true_and]

theorem remaining (_l : i<v.length) (a : p≤v.length+i) :
    (present v p).drop (i+1)=blank (v.length-i-1) := by
  apply List.ext_getElem
  · simp only [List.length_drop,size,blank,List.length_replicate];omega
  intro j y z
  rw [List.getElem_drop]
  simp [present,blank,show ¬v.length+(i+1+j)≤p by omega]

theorem pending (l : i<v.length) (a : v.length+i≤p+1) (c : p≤v.length+i) :
    source (present v p) (2*(v.length+i))=
      low (false::(decide (v.length+i≤p) && v[i])::tail v i) := by
  have y : i<(present v p).length := by rw [size];omega
  have e : (present v p)[i]'y=(decide (v.length+i≤p) && v[i]) := by
    simp only [present,List.getElem_ofFn]
  rw [even (Or.inl (by rw [size];omega)),tape,
    if_neg (by rw [size];omega),
    show v.length+i-(present v p).length=i by rw [size];omega,
    (back y).1,remaining l c,loaded_part l a,e]
  rfl

theorem change (l : i<v.length) :
    let j := 2*(v.length+i)
    CTS.next (inspect v (j-1))=low (false::false::tail v i) ∧
    inspect v j=low (false::v[i]::tail v i) ∧
    inspect v (j+1)=high (v[i]::tail v i) := by
  dsimp only
  have a : 0<v.length := by omega
  have b := pending l (p:=v.length+i-1) (by omega) (by omega)
  rw [decide_eq_false (by omega),Bool.false_and] at b
  have c := pending l (p:=v.length+i) (by omega) (by omega)
  rw [decide_eq_true (Nat.le_refl _),Bool.true_and] at c
  rw [physical a (.inl (by omega)),physical a (.inl (by omega)),physical a (.inl (by omega)),
    ←successor,Nat.sub_add_cancel (by omega),show (2*(v.length+i)-1)/2=v.length+i-1 by omega,
    show 2*(v.length+i)/2=v.length+i by omega,
    show (2*(v.length+i)+1)/2=v.length+i by omega,b,c,successor,c,(first_zero _).2]
  exact ⟨rfl,rfl,rfl⟩

theorem regular (a : 0<v.length) (l : allowed v (j+1))
    (g : ∀i,i<v.length → j+1≠2*(v.length+i)) :
    Spool.Next (inspect v j) (inspect v (j+1)) := by
  refine ⟨active a (l.imp_left (by omega)),?_⟩
  rw [physical a (l.imp_left (by omega)),physical a l,successor]
  by_cases c : j<2*v.length-1
  · rw [blank_at (by omega),blank_at (by omega)]
  by_cases h : 4*v.length≤j+2
  · rw [done (by omega),done (by omega)]
  have u := g ((j+1)/2-v.length) (by omega)
  rw [show j/2=(j+1)/2 by omega]

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Reel.Serial
