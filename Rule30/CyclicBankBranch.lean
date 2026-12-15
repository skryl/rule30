import Rule30.CyclicBankGate

/-! Two independently writable data inputs. Every assignment, including
the unequal ones, reaches both ports. The untouched control and actual
template bits are fixed across this four-way intervention. -/
namespace Rule30.CyclicBank
open Plan.Packed
set_option Elab.async false

/-- Every edited pair is read in both stations. The rest of the
control and the two physical appendant templates are unchanged. -/
theorem channels (s : Bank) (i : Nat) (y : Row)
    (h : ∀ j>245-272*(i:Int), y j=run (row s) 9 j) :
    let x := run y (272*i)
    let z := east (run y (272*i+34))
    (∀ j≥244, z j=x j) ∧ (∀ j≥244, x j=y (j-272*(i:Int))) ∧
    clock z=true ∧ Template z ∧ z 246=(s i).present := by
  let a := 244-272*(i:Int)
  let x := run y (272*i)
  let z := east (run y (272*i+34))
  have g : ∀ j>a+1, y j=run (row s) 9 j := fun j l => h j (by unfold a at l;omega)
  have one (j : Int) (l : j≥244) : x j=y (j-272*(i:Int)) := by
    have e := pairKeep s 9 y a g (8*i) _ (show j-272*(i:Int)≥a by unfold a;omega)
    rw [Ruler.frame,show 34*(8*i)=272*i by omega,
      show j-272*(i:Int)+↑(272*i:Nat)=j by omega] at e
    exact e
  have two (j : Int) (l : j≥244) : z j=x j := by
    have e := pairKeep s 9 y a g (8*i+1) _ (show j-272*(i:Int)≥a by unfold a;omega)
    rw [Ruler.frame,show 34*(8*i+1)=272*i+34 by omega,
      show j-272*(i:Int)+↑(272*i+34:Nat)=j+34 by omega] at e
    exact e.trans (one j l).symm
  have above (j : Int) (l : j≥246) : z j=run (row s) (272*i+9) j := by
    rw [two _ (by omega),one _ (by omega),h _ (by omega)]
    have v := pairKeep s 9 (run (row s) 9) a (fun _ _ => rfl)
      (8*i) _ (show j-272*(i:Int)≥a by unfold a;omega)
    rw [Ruler.frame,show 34*(8*i)=272*i by omega,
      show j-272*(i:Int)+↑(272*i:Nat)=j by omega,←run_add,Nat.add_comm] at v
    exact v.symm
  refine ⟨two,one,?_,?_,(above 246 (by decide)).trans (stored.port s i).2.2⟩
  · have v := clock.exact s (272*i+9)
    rw [clock,decide_eq_true (by omega)] at v
    change clock z=true
    rw [clock,above _ (by decide),above _ (by decide),above _ (by decide),
      above _ (by decide),above _ (by decide),v]
  change Template z
  rw [Template,above _ (by decide),above _ (by decide),above _ (by decide),above _ (by decide)]
  exact template s i

theorem branch (s : Bank) (i : Nat) (y : Row)
    (h : ∀ j>245-272*(i:Int), y j=run (row s) 9 j) :
    let a := 244-272*(i:Int)
    let first := receive (run y (272*i))
    let after := second (run y (272*i+34))
    first=(if (s i).present then [y a,y (a+1)] else []) ∧
    after=applyPair first := by
  let x := run y (272*i)
  let z := east (run y (272*i+34))
  obtain ⟨same,first,c,t,o⟩ := channels s i y h
  change ∀ j≥244, z j=x j at same
  change ∀ j≥244, x j=y (j-272*(i:Int)) at first
  change clock z=true at c
  change z 246=(s i).present at o
  have e : receive z=receive x := by
    unfold receive occupied clock
    rw [same 267 (by decide),same 271 (by decide),same 279 (by decide),
      same 296 (by decide),same 297 (by decide),same (244+2) (by decide),
      same 244 (by decide),same (244+1) (by decide)]
  have m : receive z=if (s i).present then [y (244-272*(i:Int)),y (244-272*(i:Int)+1)] else [] := by
    rw [receive,c,if_pos rfl,occupied]
    change (if z 246 then [z 244,z 245] else [])=_
    rw [o,same 244 (by decide),same 245 (by decide),first 244 (by decide),first 245 (by decide),
      show 245-272*(i:Int)=244-272*(i:Int)+1 by omega]
  exact ⟨e.symm.trans m,t.use.trans (congrArg applyPair e)⟩

/-- One raw switch on the first written letter, leaving the other letter,
the mark, the clock, and all four template bits untouched. -/
theorem switch (s : Bank) (i : Nat) (h : (s i).present=true) :
    let y := edit (run (row s) 9) (244-272*(i:Int))
    let b := (s i).high
    receive (run y (272*i))=[!b,b] ∧ second (run y (272*i+34))=act (!b) b := by
  let y := edit (run (row s) 9) (244-272*(i:Int))
  have p := (intervene s i).2.2.1
  have q := (branch s i y (fun j l => by unfold y;rw [edit,if_neg (by omega)])).2
  rw [h,if_pos rfl] at p
  rw [p] at q
  exact ⟨p,q⟩

end Rule30.CyclicBank
