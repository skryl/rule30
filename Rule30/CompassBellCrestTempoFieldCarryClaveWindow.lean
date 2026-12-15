import Rule30.CompassBellCrestTempoFieldCarryClaveCompile

/-! The same interval of compiled pops exposes two ordinary decoys followed by either 0000 or the actual reserved 0110. This includes every negative turn in an infinite run. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Clave
open Pulse (Word)
open Rule30.HiddenTile


open Siren (encode flag)
variable {w : Word} {i j t : Nat}

def frame (b : Bool) := encode (command false)++[false,b,b,false]

theorem writtenFlag (h : First w j) :
    (Siren.after (compiled w) (4*event w j+1)).tape=
      false::false::false::(encode (false::false::(tail w j++(command false++command false)))++flag) := by
  obtain ⟨v,e,_,_,b,_⟩ := Siren.generated _ _ _ (firstSource h)
  have c : (go (begin w) (event w j)).tape=true::v := congrArg CTS.Config.tape e
  rw [beforeMark,h.2] at c
  rw [(List.cons.inj c).2]
  exact b

theorem highFrame (h : First w j) :
    ∃z : Word,(Siren.after (compiled w) (start w j)).tape=frame true++z := by
  let u := false::false::false::encode (false::false::(tail w j++command false))
  have a : (Siren.after (compiled w) (4*event w j+1)).tape=u++frame true := by
    rw [writtenFlag h]
    unfold u frame
    simp only [List.cons_append,Siren.first,concat,List.append_assoc]
    rfl
  have e : start w j=4*event w j+1+u.length := by
    have := tailSize w j
    unfold start event u
    simp only [List.length_cons,Siren.size,List.length_append,
      show (command false).length=8 by rfl]
    omega
  rw [e,Siren.add];exact pass _ _ _ a

def residue (w : Word) (j : Nat) := tail w j++command false

theorem nextStart (w : Word) (j : Nat) :
    (go (begin w) (turn w (j+1))).tape=residue w j++command false := by
  rw [enters,queue,List.flatMap_append,residue,tail,List.append_assoc]
  rfl

theorem nextWrite (w : Word) (k : Nat) :
    (go (begin w) (turn w k+3)).tape=
      (go (begin w) (turn w k)).tape.drop 3++(command false++command false) := by
  rw [plus,leads]
  cases symbol w k <;> simp [go,iterateSource,pop,rule,command] <;> rfl

theorem lowFrame (h : Earlier w j) (b : symbol w j=false) :
    ∃z : Word,(Siren.after (compiled w) (start w j)).tape=frame false++z := by
  have l : (residue w j).length=turn w j := by
    rw [residue,List.length_append];exact tailSize _ _
  let u := encode ((residue w j).drop 3)
  let i := turn w (j+1)+3
  have e : start w j=4*i+u.length := by
    rw [show u.length=4*((residue w j).drop 3).length from Siren.size _,List.length_drop,l]
    have := tailSize w j
    unfold start i turn at *;omega
  have a : (Siren.after (compiled w) (4*i)).tape=
      u++(frame false++((encode (command false)).drop 4++encode (command false))) := by
    rw [preTape (advance h b) (by unfold i event;omega)]
    unfold i u
    rw [nextWrite,nextStart,List.drop_append_of_le_length (by rw [l];have := tailSize w j;omega),
      List.append_assoc,concat,concat,concat]
    rfl
  rw [e,Siren.add]
  obtain ⟨z,g⟩ := pass _ _ _ a
  rw [List.append_assoc] at g
  exact ⟨_,g⟩

theorem window (h : Earlier w j) :
    ∃z : Word,(Siren.after (compiled w) (start w j)).tape=frame (symbol w j)++z := by
  cases b : symbol w j
  · exact lowFrame h b
  exact highFrame ⟨h,b⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Clave
