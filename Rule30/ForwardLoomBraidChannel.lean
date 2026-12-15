import Rule30.ForwardLoomBraidHold

/-! A protected stream sends b,0,b,0 for each free bit b. At each block
boundary the latch is the original value even when the stream is unknown.
The only initial difference selecting that value is physical site seven. -/
namespace Rule30.ForwardLoom.Braid

def channel (s : Program) : Program
  | 0 => false
  | j+1 => if j%2=0 then s (j/4) else false

def input (a : Bool) : State := ⟨false,!a,true,false⟩
def seed (s : Program) (a : Bool) := board (differences (channel s)) (input a)

theorem single (s : Program) (j : Int) :
    seed s false j≠seed s true j ↔ j=7 := by
  by_cases a : j<0
  · simp [seed,board,a,show j≠7 by omega]
  rw [seed,seed,board,board,if_neg a,if_neg a]
  by_cases b : j.toNat<9
  · have w : ∀i : Fin 9,
        (input false).word.testBit i.val≠(input true).word.testBit i.val ↔ i.val=7 := by decide
    exact (w ⟨_,b⟩).trans (by simp;omega)
  have off (d : Bool) : (input d).word.testBit j.toNat=false :=
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le
      (show (input d).word<2^9 by cases d <;> decide)
      (Nat.pow_le_pow_right (by decide) (by omega)))
  rw [off,off]
  simp [show j≠7 by omega]

theorem arrival (s : Program) (a : Bool) (k : Nat) :
    pin (seed s a) k=channel s k :=
  independent (channel s) false (!a) true k

theorem bits (s : Program) (k : Nat) :
    channel s (4*k+1)=s k ∧ channel s (4*k+2)=false ∧
    channel s (4*k+3)=s k ∧ channel s (4*k+4)=false := by
  simp only [channel,if_pos (show 4*k%2=0 by omega),if_neg (show (4*k+1)%2≠0 by omega),
    if_pos (show (4*k+2)%2=0 by omega),if_neg (show (4*k+3)%2≠0 by omega),
    show 4*k/4=k by omega,show (4*k+2)/4=k by omega,and_self]

theorem protectedBit (s : Program) (a : Bool) (k : Nat) :
    latch (seed s a) (4*k+1)=a := by
  have g : Station (seed s a) (differences (channel s)) 0 := start _ _
  induction k with
  | zero =>
    change (read (frame (seed s a) (0+1))).latch=a
    rw [g.transition,seed,initial]
    cases a <;> rfl
  | succ k ih =>
    have z : pin (seed s a) (4*k)=false := by
      rw [arrival]
      cases k with
      | zero => rfl
      | succ k => rw [show 4*(k+1)=4*k+4 by omega];exact (bits s k).2.2.2
    have u : latch (seed s a) (4*k+2)=latch (seed s a) (4*k+1) := by
      change (read (frame (seed s a) (4*k+1+1))).latch=_
      rw [g.transition]
      have v : (read (frame (seed s a) (4*k+1))).mid=pin (seed s a) (4*k) :=
        congrArg State.mid (g.transition (4*k))
      simp [State.tick,v,z]
      rfl
    obtain ⟨c,d,e,f⟩ := bits s k
    rw [show 4*(k+1)+1=4*k+5 by omega,g.accumulate (4*k+2),g.accumulate (4*k+1),
      g.accumulate (4*k),u,ih,z]
    simp only [arrival,c,d,e]
    cases a <;> cases s k <;> rfl

theorem readout (s : Program) (a : Bool) (k : Nat) :
    let y := run (seed s a) (32*k+8)
    y (2-24*↑k)=a ∧ y (-6-24*↑k)=s k := by
  have u := protectedBit s a k
  have v := (arrival s a (4*k+1)).trans (bits s k).1
  rw [latch,frame,view,origin,show 8*(4*k+1)=32*k+8 by omega] at u
  rw [pin,frame,view,origin,show 8*(4*k+1)=32*k+8 by omega] at v
  dsimp only
  exact ⟨(congrArg _ (by omega : (2-24*↑k:Int)= -6*↑(4*k+1:Nat)+8)).trans u,
    (congrArg _ (by omega : (-6-24*↑k:Int)= -6*↑(4*k+1:Nat)+0)).trans v⟩

end Rule30.ForwardLoom.Braid
