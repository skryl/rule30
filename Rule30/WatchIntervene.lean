import Rule30.WatchCondition

/-!
The carried bit is decisive all along its path. The number of
crossings before a change and the remaining distance afterwards
can be chosen independently and without a bound.
-/
namespace Rule30.Watched.Control.Twelve

open Store

private theorem same (n x y : Nat) : Match (pack n x) (pack n y) (12*n) := by
  intro i hi
  have a (z : Nat) : (pack n z).testBit i=(1992:Nat).testBit (i%12) := by
    have k : Match (pack n z >>> (12*(i/12))) 1992 12 :=
      Match.same (count n z (by omega))
    have e := k (i%12) (by omega)
    rw [Nat.testBit_shiftRight,show 12*(i/12)+i%12=i by omega] at e
    exact e
  exact (a x).trans (a y).symm

theorem atSite (d r x i : Nat) (cs : List Nat) :
    start d r x cs (1+↑(12*d+i))=x.testBit i := by
  rw [start,launchBits,Control.right,←Nat.testBit_shiftRight,extract]

theorem flip_word (d r x : Nat) (cs : List Nat) :
    flip (start d r x cs) (4+↑(12*d))=start d r (x ^^^ 8) cs := by
  funext i
  rw [flip]
  by_cases h : i≤0
  · obtain ⟨j,rfl⟩ : ∃ j : Nat,i= -↑j := ⟨(-i).toNat,by omega⟩
    rw [if_neg (by omega),start,start,launchBits,launchBits,Control.left,Control.left]
  obtain ⟨j,rfl⟩ : ∃ j : Nat,i=1+↑j := ⟨(i-1).toNat,by omega⟩
  by_cases lt : j<12*d
  · rw [if_neg (by omega),start,start,launchBits,launchBits,Control.right,Control.right]
    exact same _ _ _ j lt
  obtain ⟨k,rfl⟩ : ∃ k,j=12*d+k := ⟨j-12*d,by omega⟩
  rw [atSite,atSite,Nat.testBit_xor,show 8=2^3 by decide,Nat.testBit_two_pow]
  by_cases u : k=3
  · rw [if_pos (by omega)];simp [u]
  rw [if_neg (by omega)]
  simp [u,Ne.symm u]

variable {x : Nat} {q : Bool}

private theorem outcome {w : Nat} {s : Row} {t : Nat}
    (a : Held w q) (g : Gap s t (input probe w)) :
    alarm.eventually s ↔ q=true := by
  rw [g.eventual]
  cases q
  · exact iff_of_false (skip a.value) (by decide)
  exact iff_of_true ⟨_,(take a.value).1⟩ rfl

theorem reversal (h : Tag x q) (n : Nat) :
    let s := start (n+1) (n+1) x probe
    let i := (4:Int)+↑(12*(n+1))
    s i=q ∧ (alarm.eventually (flip s i) ↔ ¬alarm.eventually s) := by
  obtain ⟨a,b⟩ := transfer h (n+1) probe
  have u : (x ^^^ 8).testBit 0=true := by rw [Nat.testBit_xor,h.odd];rfl
  have j : Tag (after (x ^^^ 8) (n+1)) (phase q n) := h.flip.after n
  obtain ⟨c,d⟩ := equal j u probe
  dsimp only
  rw [flip_word,outcome a b,outcome c d,phase_next]
  refine ⟨?_,?_⟩
  · rw [show (4:Int)+↑(12*(n+1))=1+↑(12*(n+1)+3) by omega,atSite,h.value]
  unfold phase
  cases q <;> cases decide (n%2=1) <;> decide

end Rule30.Watched.Control.Twelve
