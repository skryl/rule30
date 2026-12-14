import Rule30.WatchHeadCompareStart

/-!
Only on a tie does the changed B site supply the leading pulse.
A one-site edit then changes the comparison and swaps which literal
record is written. The ordinary reader ignores the unselected bit.
-/
namespace Rule30.HeadCompare
open HeadBalances (Holds observe)

variable {v : Row} {j : Int} {a : Nat} {x y z r e : Bool}

theorem Path.revise (h : Path v j a x y z r e) (p : Bool) :
    Path (HeadSplit.put v (j+17+2*↑(ticks a)) p) j a x y z p e := by
  have g := length a
  constructor
  · intro i hi
    rw [HeadSplit.put,if_neg (by omega),h.packet _ hi]
  · intro i l b
    rw [HeadSplit.put,if_neg (by omega),h.clear _ l b]
  intro i hi
  have k : ∀ r e p : Bool, ∀ i : Fin 13, (mark p e).testBit i.val =
      if i.val=0 then p else (mark r e).testBit i.val := by decide +kernel
  rw [k r e p ⟨i,hi⟩,HeadSplit.put]
  simp only [show j+17+2*↑(ticks a)+↑i=j+17+2*↑(ticks a) ↔ i=0 by omega,h.flag i hi]

theorem Path.redirect (h : Path v j a x y z r e) (p : Bool) :
    let w := HeadSplit.put v (j+17+2*↑(ticks a)) p
    run w (ticks a) (j+↑(ticks a)+17)=(!p) ∧
    Fields (run w (ticks a+10)) (j+↑(ticks a)+10) (writeX x p) (writeY y p) z :=
  ⟨(h.revise p).meeting.2.1,(h.revise p).write.values.1⟩

namespace Case
variable (c : Case)

/-- Both original full amounts and the new ones are decoded from
the corresponding physical rows before the comparison is consumed. -/
theorem account :
    let old := observe c.seed c.prior.left (c.prior.right+5)
    let new := observe (run c.seed 512) c.now.left (c.now.right+5)
    old.a=c.a ∧ new.a=old.a ∧ old.b+1=new.b ∧ new.b=c.b ∧
    decide (old.a=old.b)=decide (c.gap=1) ∧ decide (new.a=new.b)=c.equal := by
  dsimp only
  rw [c.initial.read.2.2,c.launch.balances.read.2.2,c.previous_equal,c.current_equal]
  exact ⟨rfl,rfl,by change c.b-1+1=c.b;unfold b a;omega,rfl,rfl,rfl⟩

theorem first :
    let v := run c.seed 512
    (∀ s<c.time-1, ∀ i, 1051≤i → i≤1053 → run v s i=false) ∧
    run v (c.time-1) 1051=true ∧ run v (c.time-1) 1052=false ∧
    run v (c.time-1) 1053=c.equal ∧ run v c.time 1052=(!c.equal) := by
  have p := c.positions.2.2.1
  have u := c.launch.path.first
  change c.start+↑(ticks c.delay)=1035 at p
  dsimp only at u
  rwa [show c.start+17+↑(ticks c.delay)=1052 by omega] at u

theorem outcome :
    let t := 512+c.time
    let r := decide (c.now.a=c.now.b)
    Fields (run c.seed t) 1035 c.x c.y c.z ∧ run c.seed t 1052=(!r) ∧
    Fields (run c.seed (t+10)) 1045 (writeX c.x r) (writeY c.y r) c.z ∧
    run c.seed (t+10) 1049=r ∧
    run c.seed (t+14) 1049=(c.z ^^ select c.x c.y r) := by
  have p := c.positions.2.2.1
  change c.start+↑(ticks c.delay)=1035 at p
  have m := c.launch.path.arrival.load
  have w := c.launch.path.write.values
  have f := c.launch.path.result (by simp)
  rw [p,←run_add] at m
  rw [p,←run_add,←Nat.add_assoc,Bool.or_self] at w
  rw [p,←run_add,←Nat.add_assoc] at f
  dsimp only
  rw [c.current_equal]
  exact ⟨m.1,m.2, w.1,w.2,f⟩

theorem used (u w : Bool) :
    run (replace (run c.seed (512+c.time+10)) 1045 u w) 4 1049=read u w c.z c.equal := by
  have p := c.positions.2.2.1
  change c.start+↑(ticks c.delay)=1035 at p
  have y := c.launch.path.write.test u w
  rw [p,←run_add,←Nat.add_assoc,Bool.or_self] at y
  exact y

theorem on_tie (h : c.gap=0) (p : Bool) :
    let w := HeadSplit.put (run c.seed 512) (c.now.right-15) p
    run w c.time 1052=(!p) ∧
    Fields (run w (c.time+10)) 1045 (writeX c.x p) (writeY c.y p) c.z := by
  obtain ⟨_,_,g,k,_⟩ := c.positions
  change c.start+↑(ticks c.delay)=1035 at g
  change c.start+17+2*↑(ticks c.delay)+1024*↑c.gap=c.now.right-15 at k
  have s := c.launch.path.redirect p
  rw [show c.start+17+2*↑(ticks c.delay)=c.now.right-15 by omega,g] at s
  exact s

end Case
end Rule30.HeadCompare
