import Rule30.BobbinRelayRailFifteenBranchPickFlip

/-!
Both marker choices can start from one bit at ray 28. In the first
tick that bit affects two cells. The second tick leaves a single
complemented bit at ray 28, followed by the same arbitrary tail.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Flip
open RingScan Carry Shadow.Control Counter
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000

def initialWord (b : Bool) : Tape :=
  (if b then 0x762390b89c9 else 0x762290b89c9 : Nat).testBit
def sourceWord (b : Bool) : Tape :=
  (if b then 0xef32191ccd1 else 0xef33191ccd1 : Nat).testBit

def init (b : Bool) (s : Tape) := Rec.concat (initialWord b) 44 s
def source (b : Bool) (s : Tape) := passes (init b s) 2

theorem boot (b : Bool) (s : Tape) : At (init b s) 44 (incoming b 0) := by
  have t (b : Bool) :
      walk (List.replicate 16 cold) (initialWord b) 44=incoming b 0 := by
    cases b <;> decide +kernel
  have w : ∀ j<44,init b s j=initialWord b j := fun _ l => if_pos l
  cases b <;> exact (launch w 16).trans (t _)

theorem tail (b : Bool) (s : Tape) : drop (init b s) 44=s := Rec.tail _ _ _

theorem generated (b : Bool) (s : Tape) : steps (source b s) 2=init b s :=
  RingScan.cancel _ _

theorem sourceTail (b : Bool) (s : Tape) : drop (source b s) 44=send hot (send cold s) := by
  have a := (head (boot b s)).1
  have c : state (scan (init b s)) 44=hot :=
    (List.cons.inj (head (boot b s)).2).1
  change drop (scan (scan (init b s))) 44=_
  rw [handover,c,handover,a,tail]

theorem sourcePrefix (b : Bool) (s : Tape) (j : Nat) (l : j<44) :
    source b s j=sourceWord b j := by
  have d (b : Bool) (j : Fin 44) : passes (initialWord b) 2 j.val=sourceWord b j.val := by
    decide +revert +kernel
  have w : ∀ j<44,init b s j=initialWord b j := fun _ l => if_pos l
  exact (Rec.equalPasses w 2 j l).trans (d b ⟨j,l⟩)

theorem sourcePin (b : Bool) (s : Tape) : source b s 28=(!b) := by
  rw [sourcePrefix _ _ _ (by decide)]
  cases b <;> rfl

theorem initPin (b : Bool) (s : Tape) : init b s 28=b := by cases b <;> rfl

theorem initChange (b v : Bool) (s : Tape) : replace (init b s) 28 v=init v s := by
  have r (b v : Bool) (j : Fin 44) :
      j.val≠28 → initialWord b j.val=initialWord v j.val := by decide +revert +kernel
  funext j
  rw [replace]
  split
  · subst j;exact (initPin v s).symm
  rw [init,init,Rec.concat,Rec.concat]
  split
  · exact r b v ⟨j,by assumption⟩ (by assumption)
  rfl

theorem sourceChange (b v : Bool) (s : Tape) :
    replace (source b s) 28 (!v)=source v s := by
  have r (b v : Bool) (j : Fin 44) :
      j.val≠28 → sourceWord b j.val=sourceWord v j.val := by decide +revert +kernel
  funext j
  rw [replace]
  split
  · subst j;exact (sourcePin v s).symm
  by_cases h : j<44
  · rw [sourcePrefix b s j h,sourcePrefix v s j h]
    exact r b v ⟨j,h⟩ (by assumption)
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt h)
  exact congrFun ((sourceTail b s).trans (sourceTail v s).symm) i

theorem generatedPair (b : Bool) (s : Tape) :
    steps (source b s) 1 28=(!b) ∧ steps (source b s) 1 29=b := by
  have a : steps (source b s) 1=scan (init b s) := invert _
  rw [a]
  have w : ∀ j<44,init b s j=initialWord b j := fun _ l => if_pos l
  change passes (init b s) 1 28=_ ∧ passes (init b s) 1 29=_
  rw [Rec.equalPasses w 1 28 (by decide),Rec.equalPasses w 1 29 (by decide)]
  cases b <;> decide +kernel

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Flip
