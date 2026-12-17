import Rule30.PentaTollSwiftWakeRulerSmooth

/-!
The first report can move by an arbitrarily large interval. Two
ordinary inputs initially differ at one literal, then at exactly one
raw sum cell in the entire first row. Changing this one generated cell
changes the first report of both fixed tests from any chosen later
packet to any chosen earlier packet.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.ArrayGate
set_option Elab.async false
set_option maxHeartbeats 1600000

def cold : Inputs := ⟨false,true,false⟩
def hot : Inputs := cold.toggle
def waitFor (j : Nat) := List.replicate j cold ++ [hot]
def earlier (i j : Nat) := (waitFor j).set i hot
def First (f : Nat → Prop) (t : Nat) := f t ∧ ∀ s,s<t → ¬f s
def Both (w : List Inputs) (i : Nat) :=
  First (pulse w) (whenAt i) ∧ First (signal w) (whenAt i)

variable {i j : Nat} {w : List Inputs}

theorem prior (a : i<j) : (waitFor j)[i]?=some cold := by
  rw [waitFor,List.getElem?_append_left (by rw [List.length_replicate];omega),
    List.getElem?_replicate_of_lt a]

theorem report (a : w[i]?=some hot) (b : ∀ n,n<i → w[n]?=some cold) : Both w i := by
  have h : high w i := ⟨hot,a,rfl⟩
  have v (n : Nat) (l : n<i) : ¬high w n := by
    rintro ⟨p,g,k⟩
    rw [b n l] at g
    cases g
    contradiction
  exact ⟨firstPulse h v,earliest h v⟩

theorem delayed (j : Nat) : Both (waitFor j) j := by
  apply report _ (fun _ l => prior l)
  have e := List.getElem?_concat_length (l:=List.replicate j cold) (a:=hot)
  rw [List.length_replicate] at e
  exact e

theorem advanced (a : i<j) : Both (earlier i j) i := by
  refine report (List.getElem?_set_self (existsAt (prior a))) ?_
  intro n l
  rw [earlier,List.getElem?_set_ne (by omega)]
  exact prior (by omega)

theorem shift (a : i<j) :
    let x := seed (data (waitFor j))
    let y := seed (data (earlier i j))
    y=Stream.flip x (origin i) ∧
    run x 1 (origin i+1)=true ∧ run y 1=Stream.flip (run x 1) (origin i+1) ∧
    Both (waitFor j) j ∧ Both (earlier i j) i ∧ whenAt i<whenAt j :=
  ⟨literal (prior a),sumSite (prior a),sole (prior a) rfl,delayed j,advanced a,increasing a⟩

theorem unbounded (i n : Nat) :
    ∃ j,i<j ∧ whenAt i+n<whenAt j ∧ Both (waitFor j) j ∧ Both (earlier i j) i := by
  let j := i+whenAt i+n+1
  have e : i<j := by unfold j;omega
  refine ⟨j,e,?_,delayed j,advanced e⟩
  have b : j<2^(depth j) := Nat.lt_of_le_of_lt (by unfold depth;omega) Nat.lt_two_pow_self
  have l : whenAt i+n<j := by unfold j;omega
  exact Nat.lt_trans l (Nat.lt_trans b (Nat.lt_add_of_pos_right (by decide)))

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.ArrayGate
