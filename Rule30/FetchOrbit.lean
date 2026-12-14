import Rule30.FetchReady

/-!
A complete unedited scan. After the upper operand's original ray
has been overwritten by the XOR, another cell which was just zero
receives the old operand. The old operand can be selected even
though it is no longer in its original position.
-/
namespace Rule30.Fetch
open Diagonal.Packets.Ground (right)

structure Step (r : Row) (t : Nat) (j : Int) (s : Bool) (d : Pair) : Prop where
  state : right r t (j+4)=s
  priorA : right r (t+128) (j-267)=(!d.1)
  priorB : right r (t+128) (j-199)=(!d.2)
  storedA : right r (t+129) (j-267)=d.1
  storedB : right r (t+129) (j-199)=d.2
  data : right r (t+137) (j-199)=d.2
  source : right r (t+137) (j-198)=s
  idle : right r (t+137) (j-197)=false
  xor : right r (t+138) (j-199)=command s d.2
  selector : right r (t+163) (j-238)=s
  priorX : right r (t+164) (j-267)=(!d.1)
  priorY : right r (t+164) (j-234)=false
  left : right r (t+165) (j-267)=d.1
  copied : right r (t+165) (j-234)=d.2
  result : right r (t+312) (j-454)=pick d s

theorem effect {r : Row} {t : Nat} {j : Int} {s : Bool} {p : Tape}
    (h : Ready (run r t) (j+4+t) s p) : Step r t j s (p 0) := by
  obtain ⟨a,b⟩ := before h
  obtain ⟨c,d⟩ := stored h
  obtain ⟨e,f,g⟩ := gate h
  have q := (overwrite h).2
  have y := (controls h (command s (p 0).2)).2
  rw [ordinary_decision h,(normal s (p 0).1 (p 0).2).1] at y
  have z := blank_cell h (command s (p 0).2) s
  rw [ordinary_set h,← run_add,show 163+1=164 by decide] at z
  obtain ⟨l,m⟩ := actual h
  have next : Ready (run (run r t) 312) (j+4+↑t-146)
      (pick (p 0) s) (fun i => p (i+1)) := by
    rw [show j+4+↑t-146=j+4+↑t+↑reader.ticks-↑reader.width by
      change j+4+↑t-146=j+4+↑t+312-458;omega]
    exact h.next valid
  have n := incoming next
  simp only [← run_add] at a b c d e f g q y z l m n
  have w := incoming h
  refine ⟨w,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals unfold right
  · rw [show j-267+↑(t+128:Nat)=j+4+↑t-143 by omega,a]
  · rw [show j-199+↑(t+128:Nat)=j+4+↑t-75 by omega,b]
  · rw [show j-267+↑(t+129:Nat)=j+4+↑t-142 by omega,c]
  · rw [show j-199+↑(t+129:Nat)=j+4+↑t-74 by omega,d]
  · rw [show j-199+↑(t+137:Nat)=j+4+↑t-66 by omega,e]
  · rw [show j-198+↑(t+137:Nat)=j+4+↑t-65 by omega,f]
  · rw [show j-197+↑(t+137:Nat)=j+4+↑t-64 by omega,g]
  · rw [show j-199+↑(t+138:Nat)=j+4+↑t-65 by omega,q]
  · rw [show j-238+↑(t+163:Nat)=j+4+↑t-79 by omega,y]
  · rw [show j-267+↑(t+164:Nat)=j+4+↑t-107 by omega,z.1]
  · rw [show j-234+↑(t+164:Nat)=j+4+↑t-74 by omega,z.2]
  · rw [show j-267+↑(t+165:Nat)=j+4+↑t-106 by omega,l]
  · rw [show j-234+↑(t+165:Nat)=j+4+↑t-73 by omega,m]
  · rw [show j-454+↑(t+312:Nat)=j+4+↑t-146 by omega,n]

theorem scan (s : Bool) (p : Tape) (k : Nat) :
    Step (seed s p) (clock k) (edge k) (eval s p k) (p k) := by
  have h := orbit s p k
  rw [index] at h
  simpa only [skip,Nat.zero_add] using effect h

theorem next_selection (s : Bool) (p : Tape) (k : Nat) :
    let r := seed s p
    let t := clock k
    let x := right r (t+165) (lower k)
    let y := right r (t+165) (fresh k)
    let e := right r (t+163) (edge k-238)
    right r (t+449) (upper (k+1)+1)=pick (x,y) e ∧
    right r (t+450) (upper (k+1))=command (pick (x,y) e) (p (k+1)).2 := by
  have h := scan s p k
  have a := scan s p (k+1)
  have b := a.source
  have c := a.xor
  rw [eval_step,show clock (k+1)+137=clock k+449 by unfold clock;omega,
    show edge (k+1)-198=upper (k+1)+1 by unfold upper;omega] at b
  rw [eval_step,show clock (k+1)+138=clock k+450 by unfold clock;omega] at c
  dsimp only [lower,fresh]
  rw [h.left,h.copied,h.selector]
  exact ⟨b,c⟩

end Rule30.Fetch
