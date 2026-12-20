import Rule30.GridRevisitDemo

/-!
A second pair on a 23-tick clock. A diagnostic complement of the
previous output at site 1 changes just site 3 in the five relevant
cells of the next gate. Check all 55 links separately in both runs.
-/
namespace Rule30.Grid.Revisit.Loop
open HiddenTile (Strip)
open DelayWord.Receiver (cone evolved)
open Wire.Beat (clock)
open Demo (message goal cells gate)

def base : Nat := 0x1020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204297ef44038973b4d0e2040810204081020762522164c53b15f17070fe0e277847547de888ad2f3460be53bc62f7907975b17128672b884014c302a609c532a88704a18c1beb9823c594669a054497c974781563f2db3c620bef4846895a7d1a805a792269460d47dcc72f4b04ed56644ef92b1520905511689f44b29b6e22ef02351c03865a8468e0333e187c6470e540958e5041ae35177d8f6130f4686e4c25588976d5a82877e19d3cc5b09ba23ce6
def packed (hold : Bool) := if hold then base ^^^ 2^1338 else base
def seed (hold : Bool) : Row := fun j =>
  if -1414≤j ∧ j≤1416 then (packed hold).testBit (j+1414).toNat else clock 0 j
def time (i : Nat) := 148+23*i
def result (i : Nat) := time i+2
def altered (b : Bool) (i : Nat) := Feedback.invert (run (seed b) (result i)) 1

set_option exponentiation.threshold 2048 in
theorem one (j : Int) : seed true j=if j= -76 then !seed false j else seed false j := by
  rw [seed,seed]
  split
  · rw [show packed true=base ^^^ 2^1338 from rfl,Nat.testBit_xor,Nat.testBit_two_pow]
    by_cases b : j= -76
    · subst j
      simp [packed]
    simp [b,show 1338≠(j+1414).toNat by omega,packed]
  rw [if_neg (by omega)]

theorem initial (hold : Bool) : Strip (seed hold) (-1414) 2831 (packed hold) := by
  intro i l
  rw [seed,if_pos (by omega),show (-1414+↑i+1414:Int).toNat=i by omega]

def changed (b : Bool) (i : Nat) :=
  evolved (result i) (packed b) ^^^ 2^(1415-result i)

set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

theorem check : ∀ b : Bool, ∀ i : Fin 56,
    (evolved (time i.val) (packed b) >>> (1413-time i.val)) % 32=goal b (message i.val) :=
  by decide +kernel

theorem check_change : ∀ b : Bool, ∀ i : Fin 55,
    (evolved 21 (changed b i.val) >>> (1413-time (i.val+1))) % 32=
      goal (!b) (message (i.val+1)) := by decide +kernel

theorem window (b : Bool) {i : Nat} (l : i<56) :
    Strip (run (seed b) (time i)) (-1) 5 (goal b (message i)) := by
  intro k p
  have a := cone (initial b) (time i) (1413-time i+k) (by unfold time;omega)
  have e := check b ⟨i,l⟩
  change (evolved (time i) (packed b) >>> (1413-time i))%2^5=goal b (message i) at e
  rw [Ruler.frame,show (-1414:Int)+↑(1413-time i+k:Nat)+↑(time i)= -1+↑k by
    unfold time;omega] at a
  rw [a,←e,Nat.testBit_mod_two_pow,decide_eq_true p,Bool.true_and,Nat.testBit_shiftRight]

theorem change (b : Bool) {i : Nat} (l : i<55) :
    Strip (run (altered b i) 21) (-1) 5 (goal (!b) (message (i+1))) := by
  let s := result i
  have z : s+21=time (i+1) := by unfold s result time;omega
  have top : s≤1392 := by unfold s result time;omega
  have q : Strip (run (seed b) s) (-1414+↑s) (2831-2*s) (evolved s (packed b)) := by
    intro k r
    have a := cone (initial b) s k r
    rw [Ruler.frame,show (-1414:Int)+↑k+↑s= -1414+↑s+↑k by omega] at a
    exact a
  have f := DelayWord.Receiver.toggle q (1415-s)
  rw [show (-1414:Int)+↑s+↑(1415-s:Nat)=1 by omega] at f
  have eq : DelayWord.Receiver.flip (run (seed b) s) 1=altered b i := by
    funext j
    by_cases e : j=1 <;> simp [DelayWord.Receiver.flip,altered,Feedback.invert,DelayWord.replace,e,s]
  rw [eq] at f
  have r : Strip (altered b i) (-1414+↑s) (2831-2*s) (changed b i) := f
  intro k p
  have a := cone r 21 (1413-time (i+1)+k) (by omega)
  have e := check_change b ⟨i,l⟩
  change (evolved 21 (changed b i) >>> (1413-time (i+1)))%2^5=goal (!b) (message (i+1)) at e
  rw [Ruler.frame,show (-1414:Int)+↑s+↑(1413-time (i+1)+k:Nat)+↑(21:Nat)= -1+↑k
    by omega] at a
  rw [a,←e,Nat.testBit_mod_two_pow,decide_eq_true p,Bool.true_and,Nat.testBit_shiftRight]

theorem output (b : Bool) {i : Nat} (l : i<56) :
    run (seed b) (time i+1) 2=(message i ^^ b) ∧
    run (seed b) (result i) 1=(message i ^^ b) := by
  obtain ⟨a,f,_⟩ := gate (window b l)
  rw [result,run_add _ (time i) 2]
  exact ⟨a,f⟩

theorem link (b : Bool) {i : Nat} (l : i<55) :
    let x := run (seed b) (time (i+1))
    let y := run (altered b i) 21
    (∀ j, -1≤j → j≤2 → x j=y j) ∧ y 3= !x 3 ∧
      run (altered b i) 23 1= !run (seed b) (result (i+1)) 1 := by
  obtain ⟨a,c,d,e,f⟩ := cells (window b (show i+1<56 by omega))
  obtain ⟨m,n,p,q,r⟩ := cells (change b l)
  refine ⟨?_,r.trans (congrArg Bool.not f.symm),?_⟩
  · intro j s z
    rcases show j= -1 ∨ j=0 ∨ j=1 ∨ j=2 by omega with w|w|w|w
    · subst j;exact a.trans m.symm
    · subst j;exact c.trans n.symm
    · subst j;exact d.trans p.symm
    subst j;exact e.trans q.symm
  rw [show (23:Nat)=21+2 from rfl,run_add,(gate (change b l)).2.1,
    (output b (show i+1<56 by omega)).2]
  cases b <;> simp

end Rule30.Grid.Revisit.Loop
