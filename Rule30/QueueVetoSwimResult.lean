import Rule30.QueueVetoSwimRoute

/-! A single post-write toggle reverses precisely the selected
physical payload bit at the recomputed head. Every preceding
head has its unedited value at its own recomputed appointment. -/
namespace Rule30.QueueVeto.Swim
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue.Fast (Top)
open HiddenTile.Ivy.Fifo (Word line)
open Penta
open Penta.Needle (Counts Loaded Stamp View Key)
open Watched.Control.Motion.Vault (Ray.walk)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
open Swell (answer due)
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
open Surf

variable (a b : Bool) (w : Word) (j : Nat)

theorem previous (h : answer a b=false) (e : slot j<extent w)
    (k : Nat) (l : k<slot j) : head a b w j k=(tape a b w k).head?.getD false := by
  by_cases f : k<4
  · exact initialHeads a b w j h k f
  rw [head,Needle.head,after _ _ _ _ (by omega) l]
  exact original a b w j h (reached a b w j h e k (by omega) (by omega))
    (by omega) (by omega)

theorem eligible (h : answer a b=false) (e : slot j<extent w)
    (k : Nat) (l : k≤slot j) : k<(record a b w j k).extent := by
  have v := live a b w h k
  have z : k<k+(tape a b w k).length := by
    obtain ⟨c,y,f⟩ := List.exists_cons_of_ne_nil v
    rw [f,List.length_cons];omega
  by_cases f : k<4
  · rw [unchanged _ _ _ _ h _ (by omega),appointment _ _ _ _ (fun n _ => live _ _ _ h n)]
    exact z
  obtain ⟨_,M,r,_⟩ := reached a b w j h e k (by omega) l
  rw [r];exact z

theorem ceiling (h : answer a b=false) (e : slot j<extent w)
    (k : Nat) (l : k≤slot j) :
    (record a b w j k).date<Needle.due k (record a b w j k).extent := by
  obtain ⟨M,r⟩ : ∃M,record a b w j k=Needle.book M k (tape a b w k) := by
    by_cases f : k<4
    · exact ⟨scene a b w 0,(unchanged _ _ _ _ h _ (by omega)).trans
        (appointment _ _ _ k (fun n _ => live _ _ _ h n))⟩
    obtain ⟨_,M,r,_⟩ := reached a b w j h e k (by omega) l
    exact ⟨M,r⟩
  have g := (Needle.compact M k (tape a b w k)).2
  have t := Nat.two_pow_pos k
  rw [r,Needle.book]
  dsimp only [Needle.base,Needle.due]
  rw [Nat.add_mul,Nat.one_mul]
  exact Nat.add_lt_add_left (by omega) _

theorem chronology (h : answer a b=false) (e : slot j<extent w)
    (k : Nat) (l : k<slot j) :
    let z := Needle.due k (record a b w j (k+1)).extent
    (record a b w j k).date<z ∧ z<(record a b w j (k+1)).date := by
  have u := ceiling a b w j h e k (by omega)
  let E := (record a b w j (k+1)).extent
  have g : (record a b w j k).extent≤E := by
    change (record a b w j k).extent≤(record a b w j k).extent+
      (Needle.write (program a b w) (view a b w j) k (record a b w j k)).length
    exact Nat.le_add_right ..
  refine ⟨Nat.lt_of_lt_of_le u (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) g)),?_⟩
  have t : Needle.base (k+1) E≤(record a b w j (k+1)).date := by
    change Needle.base (k+1) E≤Needle.base (k+1) E+
      (Needle.keep k (record a b w j k)+Needle.pack (view a b w j (Needle.due k E))
      (record a b w j k).extent
      (Needle.write (program a b w) (view a b w j) k (record a b w j k)))
    exact Nat.le_add_right ..
  exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (by omega : 2*k+1<2*(k+1))
    (Nat.two_pow_pos E)) t

theorem redirected {v : Bool} (h : answer a b=false) (z : (body w)[j]?=some v) :
    let n := (record a b w j (slot j)).date
    writeTime w+2^(extent w)≤n ∧
    changed a b w j n (location a b w j n)=(!v) ∧ head a b w j (slot j)=(!v) := by
  have e := stated w z
  have f := reached a b w j h e (slot j) (by unfold slot;omega) (Nat.le_refl _)
  have g := margin a b w j f (by unfold slot;omega)
  have l := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.two_pow_pos _)) g
  have u := original a b w j h f (by unfold slot;omega) e
  rw [queued _ _ _ z h] at u
  have d : head a b w j (slot j)=(!v) := by rw [head,Needle.head,target _ _ _ _ l,u];rfl
  refine ⟨g,?_,d⟩
  rw [head,Needle.head,view,if_neg (Nat.not_le_of_lt l)] at d
  exact d

theorem payload {v : Bool} (h : answer a b=false) (z : w[j]?=some v) :
    let r := rawIndex j
    (∀k<slot r,head a b w r k=(tape a b w k).head?.getD false) ∧
    (∀k≤slot r,k<(record a b w r k).extent) ∧
    value a b w r (writeTime w)=v ∧
    value a b w r (readTime a b w r)=v ∧ head a b w r (slot r)=(!v) := by
  have d := rawSymbol z
  have e := stated w d
  exact ⟨previous _ _ _ _ h e,eligible _ _ _ _ h e,mask _ _ _ d,read _ _ _ d h,
    (redirected _ _ _ _ h d).2.2⟩

end Rule30.QueueVeto.Swim
