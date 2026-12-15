import Rule30.CompassBellApertureSevenAskClock
import Rule30.CompassBellApertureSevenFlareFrame

namespace Rule30.Watched.Control.Seven.Edge.Ask
open Well (scanner Fires)

abbrev Device := Quay.Processor driver
def machine : Device := Well.engine (Quay.profile driver) Spring.swap

theorem period : (scanner machine).program.size=260000 := by
  have h (σ : Device) : (scanner σ).program.size=σ.symbols.length*8 := rfl
  rw [h,show machine.symbols=Well.alphabet by rfl,Well.alphabetLength]

theorem port (b : Bool) : (Well.port machine b).val=b.toNat := by
  let t := scanner machine
  change (t.position 0 (Well.Token.ticket b))%t.size=b.toNat
  rw [Nat.mod_eq_of_lt (t.inside _ _),Tag.Table.position,
    show t.boundary 0=0 by rfl,Nat.zero_add]
  cases b <;> rfl

variable (w : List Bool)

def source := Quay.initial machine (track w.tail) (seed (head w))

theorem input {n : Nat} {a : Bool} (h : w.tail[n]?=some a)
    {j : Nat} (u : j<45) :
    let c := track w.tail
    let i := 4+45*n+j
    i≤c.width ∧
      Quay.line c 0 (fun _ => false) 0 (seed (head w)) (c.width-i)=
        Scan.binary (pattern a j) true := by
  have e := List.getElem?_eq_some_iff.mp h
  have r : 4+45*n+j≤(track w.tail).width := by
    change _≤width w.tail
    unfold width
    obtain ⟨l,_⟩ := e
    omega
  refine ⟨r,?_⟩
  dsimp only
  let c := track w.tail
  let i := 4+45*n+j
  change i≤c.width at r
  change Quay.line c 0 _ _ _ (c.width-i)=_
  rw [←Nat.zero_add (c.width-i),Quay.atMask _ _ _ _ _ _ (by unfold i;omega),
    Nat.zero_add,show c.width-(c.width-i)=i by omega,Quay.flag]
  exact congrArg (fun y => Scan.binary y true) (literal w.tail h u)

abbrev physicalRow (t : Nat) := run (code.row w) t
abbrev trace := iterateSource CTS.next (source w)
abbrev Frame (t i : Nat) := Quay.Linked machine (track w.tail) t (physicalRow w t) (trace w i)

theorem origin : Frame w 0 0 := by
  have h : Quay.Placed (code.row w) (seed (head w)) := by
    intro i
    rw [encoded,row,initial,Control.right]
  exact Quay.start h

theorem boundary (t : Nat) :
    physicalRow w t 0=(track w.tail).pulse t ∧
      (detector.fires (physicalRow w (t+1)) ↔ t%15=12 ∧ physicalRow w (t+1) 3=true) := by
  simp only [physicalRow,encoded,row]
  refine ⟨(physical _ _ _).1,?_⟩
  rw [(physical _ _ _).2.1,show (t+1)%15=13 ↔ t%15=12 by omega]

private theorem combine (i j : Nat) :
    iterateSource CTS.next (trace w i) j=trace w (i+j) := by
  unfold trace
  generalize source w=x
  induction i generalizing x with
  | zero => rw [Nat.zero_add];rfl
  | succ i ih => rw [Nat.succ_add];exact ih _

theorem generated {t i j : Nat} {a : Bool} (h : Frame w t i)
    (g : Fires machine a (trace w (i+j))) :
    (source w).tape.length≤i+j ∧
    2^t≤(trace w i).tape.length ∧ (trace w i).tape.length≤j := by
  constructor
  · unfold trace at g
    rw [←Well.playNext _ (fun _ => 0)] at g
    exact Quay.generated g
  rw [←combine,←Well.playNext _ (fun _ => 0)] at g
  obtain ⟨x,_,k,r,n,p,l,_,_,_,e⟩ := h
  rw [e] at g ⊢
  exact ⟨Nat.le_trans (Nat.pow_le_pow_right (by decide) l)
    (Well.initialLength machine _ _ _ _),Well.produced (Well.unused _ _ _ _ _) g⟩

def Ticket (t i r : Nat) :=
  (source w).tape.length≤r ∧ i+2^t≤r ∧ i+(trace w i).tape.length≤r ∧
    Fires machine (physicalRow w (t+1) 3) (trace w r) ∧
    (trace w r).phase.val=(physicalRow w (t+1) 3).toNat

def Span (t i j r : Nat) :=
  i≤r ∧ r<j ∧ Frame w (t+1) j ∧
  (t%15=12 → Ticket w t i r) ∧
  ∀ k,i≤k → k<j → ((scanner machine).Mark (trace w k) ↔
    k=r ∧ detector.fires (physicalRow w (t+1)))

theorem scan {t i : Nat} (h : Frame w t i) : ∃ j r,Span w t i j r := by
  obtain ⟨c,d,v⟩ := h.leg (boundary w t).1 false
  rw [Bool.and_false,Spring.replace,if_neg (by decide)] at v
  obtain ⟨n,l,u,r,p⟩ := Flare.timed d
  simp only [combine] at u r p
  rw [←u] at v
  by_cases f : t%15=12
  · obtain ⟨a,m,g,y⟩ := p f
    obtain ⟨g1,g2,g3⟩ := generated w h g
    refine ⟨i+n,i+a,by omega,by omega,v,
      fun _ => ⟨g1,by omega,by omega,g,(congrArg Fin.val g.1).trans (port _)⟩,?_⟩
    intro k x z
    have b : (scanner machine).Mark (trace w (i+a)) ↔
        detector.fires (physicalRow w (t+1)) := by
      rw [(boundary w t).2,and_iff_right f]
      exact g.mark
    constructor
    · intro e
      have q := y (k-i) (by omega) (by rw [Nat.add_sub_of_le x];exact e)
      rw [show k=i+a by omega] at e ⊢
      exact ⟨rfl,b.mp e⟩
    rintro ⟨rfl,s⟩
    exact b.mpr s
  refine ⟨i+n,i,by omega,by omega,v,fun u => False.elim (f u),?_⟩
  intro k x z
  apply iff_of_false
  · intro g
    exact f (r.mp ⟨k-i,by omega,by rw [Nat.add_sub_of_le x];exact g⟩).1
  exact fun e => f (((boundary w t).2.mp e.2).1)

end Rule30.Watched.Control.Seven.Edge.Ask
