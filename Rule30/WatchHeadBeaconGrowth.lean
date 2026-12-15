import Rule30.WatchHeadBeaconChoice

/-!
If the first write selects the productive bank, a complete pass
erases every zero and doubles the number of ones. From then on
the queue gains one symbol per command. Both copies of the active
word remain available on the same orbit.
-/
namespace Rule30.HeadBeacon.Choice
open Rotor.Front.Pair.Compass
open Pulse (Word)
open HeadEmitter (catalog)
open Ruler (frame)

def send (b : Bool) : Word := if b then [true,true] else []
def copies (w : Word) : Word := w.flatMap send
def launchRow (z : Word) (j : Nat) (w : Word) := state z (catalog book []) j w

theorem pulse (j : Nat) (w : Word) : HeadEmitter.signal (catalog book []) j w=false := by
  simp [HeadEmitter.signal,catalog,book]

theorem rule (z : Word) (d : key z false=true) (j : Nat) (b : Bool) (w : Word) :
    output z (catalog book []) j (b::w)=send b := by
  rw [output,bank,pulse,d]
  cases b <;> rfl

theorem single (z : Word) (d : key z false=true) (j : Nat) (b : Bool) (w : Word) :
    ∃ t,32≤t ∧ frame (launchRow z j (b::w)) t=launchRow z (j+1) (w++send b) := by
  have g := transition z (catalog book []) j b w
  dsimp only at g
  rw [rule z d] at g
  exact ⟨_,(enough ..).1,g⟩

theorem pass (z : Word) (d : key z false=true) (j : Nat) (u v : Word) :
    ∃ t,32*u.length≤t ∧
      frame (launchRow z j (u++v)) t=launchRow z (j+u.length) (v++copies u) := by
  induction u generalizing j v with
  | nil => exact ⟨0,by simp,by simp [Ruler.origin,copies]⟩
  | cons b u ih =>
    obtain ⟨t,l,r⟩ := single z d j b (u++v)
    rw [List.append_assoc] at r
    obtain ⟨s,a,g⟩ := ih (j+1) (v++send b)
    refine ⟨t+s,by rw [List.length_cons];omega,?_⟩
    rw [List.cons_append,Ruler.add,r,g,List.append_assoc,List.length_cons,
      show j+1+u.length=j+(u.length+1) by omega]
    simp [copies]

theorem allOnes (w : Word) :
    ∃ n, copies (w++[true])=List.replicate (n+2) true := by
  induction w with
  | nil => exact ⟨0,rfl⟩
  | cons b w ih =>
    obtain ⟨n,g⟩ := ih
    rw [List.cons_append,show copies (b::(w++[true]))=send b++copies (w++[true]) by
      simp [copies],g]
    cases b
    · exact ⟨n,rfl⟩
    exact ⟨n+2,by simp [send,List.replicate_succ]⟩

theorem addOne (n : Nat) : List.replicate n true++send true=List.replicate (n+2) true := by
  change List.replicate n true++List.replicate 2 true=_
  rw [List.replicate_append_replicate]

theorem more (z : Word) (d : key z false=true) (j n k : Nat) :
    ∃ t,32*k≤t ∧ frame (launchRow z j (List.replicate (n+1) true)) t=
      launchRow z (j+k) (List.replicate (n+k+1) true) := by
  induction k with
  | zero => exact ⟨0,by simp,by simp [Ruler.origin]⟩
  | succ k ih =>
    obtain ⟨s,a,h⟩ := ih
    obtain ⟨t,l,r⟩ := single z d (j+k) true (List.replicate (n+k) true)
    rw [addOne,←List.replicate_succ] at r
    exact ⟨s+t,by omega,by rw [Ruler.add,h,r,show n+k+2=n+(k+1)+1 by omega,Nat.add_assoc j k 1]⟩

theorem grows (x : Word) (d : key (x++[true]) false=true) (k : Nat) :
    let z := x++[true]
    ∃ t j w,32*k≤t ∧ k<w.length ∧ frame (entry z) t=launchRow z j w := by
  let z := x++[true]
  have h : entry z=launchRow z 0 z := installed book id z
  obtain ⟨n,g⟩ := allOnes x
  obtain ⟨s,_,e⟩ := pass z d 0 (x++[true]) []
  rw [List.append_nil,List.nil_append,g] at e
  obtain ⟨t,a,r⟩ := more z d (0+z.length) (n+1) k
  exact ⟨s+t,0+z.length+k,List.replicate (n+1+k+1) true,
    by omega,by simp;omega,by rw [h,Ruler.add,e];exact r⟩

theorem active (z : Word) (d : key z false=true) (a : 0<z.length) (j : Nat) (w : Word)
    {B : Nat} (h : Span.covers (launchRow z j w) B) :
    let x := launchRow z j w
    let t := period z*HeadRom.launch j w+1
    load x z.length=z ∧ delay x=0 ∧ select x B=true ∧
      frame x 1 (target z t (z.length-1))=true := by
  have r : delay (launchRow z j w)=0 := by rw [launchRow,timing,pulse];rfl
  have g : select (launchRow z j w) B=true := by rw [launchRow,picked _ _ _ _ a h,bank,pulse,d]
  have u := distant z (HeadEmitter.deck (catalog book [])) (HeadRom.launch j w) a h
  dsimp only at u
  change select (launchRow z j w) B=frame (launchRow z j w) (delay (launchRow z j w)+1)
    (target z (period z*HeadRom.launch j w+delay (launchRow z j w)+1) (z.length-1)) at u
  rw [r,g,Nat.add_zero] at u
  exact ⟨loaded ..,r,g,u.symm⟩

end Rule30.HeadBeacon.Choice
