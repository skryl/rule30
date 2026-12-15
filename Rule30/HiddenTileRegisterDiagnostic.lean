import Rule30.HiddenTileRegisterPacket

/-! At the write tick, changing B alone produces a Hamming distance
of exactly one between the two entire reached rows. A separate
experiment changing just E at the preceding tick has the same effect
on the verdict. The encoding itself has no interventions. -/
namespace Rule30.HiddenTile.Register
open Restart (Bits)
open Ruler (frame)

def set (x : Row) (j : Int) (v : Bool) : Row := fun i => if i=j then v else x i

theorem toggle (k : Nat) (w : Bits) (b c d : Bool) (h : k≤w.count true+1) :
    run (row k w (!b) c d) (write k w.length)=
      set (run (row k w b c d) (write k w.length)) (-1) (!(sum k w b)) := by
  have p := prepared k w b c d
  have q := prepared k w (!b) c d
  funext i
  rw [set]
  split
  · rename_i e
    rw [e,(q.written h).2.2,sum,sum]
    cases generated k w <;> cases b <;> rfl
  rename_i e
  by_cases l : i< -1
  · rw [p.saved h i l,q.saved h i l,tape,tape]
    split
    · rfl
    rcases show i= -3 ∨ i= -2 by omega with z|z <;> rw [z] <;> rfl
  have r : ∀ j≥lip k w.length, row k w (!b) c d j=row k w b c d j := by
    intro j hj
    rw [separate,separate,if_neg (by omega),if_neg (by omega)]
  have u := Ruler.same r (write k w.length) (i-↑(write k w.length)) (by unfold lip;omega)
  rwa [frame,frame,Int.sub_add_cancel] at u

theorem only (k : Nat) (w : Bits) (b c d : Bool) (h : k≤w.count true+1) (i : Int) :
    run (row k w (!b) c d) (write k w.length) i≠run (row k w b c d) (write k w.length) i ↔
      i= -1 := by
  rw [toggle _ _ _ _ _ h,set]
  split
  · rename_i e
    rw [e,((prepared _ _ _ _ _).written h).2.2]
    simp
  simp_all

variable {k : Nat} {w : Bits} {x : Row} {b c d : Bool}

theorem Prepared.changeSum (a : Prepared x k w b c d) (h : k≤w.count true+1) (r : Bool) :
    detector.fires (run (set (run x (write k w.length)) (-1) r) 1) ↔
      (d ^^ (c || r))=true := by
  refine verdict (b:=b) (y:=set (run x (write k w.length)) (-1) r) r ?_ rfl
  intro i hi
  rw [set,if_neg (by omega),a.saved h i hi]

theorem Prepared.changeGenerated (a : Prepared x k w b c d) (h : k≤w.count true+1) (e : Bool) :
    detector.fires (run (set (run x (stage k w.length)) 0 e) 2) ↔
      (d ^^ (c || (b ^^ e)))=true := by
  let y := set (run x (stage k w.length)) 0 e
  have f : ∀ i : Int, i< -1 → step y i=tape b c d i := by
    intro i hi
    rw [←a.saved h i hi,←(tally k w.length).1,run,step,step]
    dsimp only [y,set]
    rw [if_neg (by omega),if_neg (by omega),if_neg (by omega)]
  apply verdict (b:=b) _ f
  obtain ⟨_,p,q,_⟩ := a.first h
  change step y (-1)=_
  rw [step,show (-1:Int)-1= -2 by decide,show (-1:Int)+1=0 by decide]
  dsimp only [y,set]
  rw [if_neg (by decide),if_neg (by decide),if_pos rfl,p,q]
  rfl

end Rule30.HiddenTile.Register
