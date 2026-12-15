import Rule30.DoubleRelayTimeline

/-!
The address of the rightmost one fixes the date. Only the last
98 cells are needed to distinguish both signed histories, even
after the two decoded states have merged.
-/
namespace Rule30.Double.Relay
open Rotor Rotor.Front.Pair.Compass Ruler
open Switch (Strip)

def edge (i : Int) := 107+64*i

def suffix (x : Row) (e : Int) :=
  Watched.pack (List.ofFn fun k : Fin 98 => x (e-97+k.val))

def date (e : Int) := (e-107)/64

/-- Advance the earlier of the two 98-cell strips until they align. -/
def branch (w : Nat) (i : Int) :=
  decide (power (-64*i).toNat w=power (64*i).toNat (head true >>> 10))

/-- At the three station dates take C directly from its live wires.
This reads even the signed results of diagnostic gate interventions. -/
def decode (x : Row) (e : Int) :=
  let i := date e
  if 0≤i ∧ i≤2 then {state false i with c:=amount x}
  else state (branch (suffix x e) i) i

variable (a : Bool) (i : Int)

theorem rightmost : row a i (edge i)=true ∧ ∀ j>edge i, row a i j=false := by
  refine ⟨?_,right a i⟩
  rw [show edge i=position i+↑(27:Nat) by unfold edge position;omega,
    controller a i,Nat.testBit_to_div_mod,decide_eq_true_eq]
  have p := Mask.code_lead unmasked (upper (state a i))
  change Mask.code unmasked (upper (state a i)) / 2^27 % 2 = 1
  omega

theorem record : Strip (row a i) (edge i-97) (suffix (row a i) (edge i)) := by
  intro k
  rw [suffix,Watched.pack_bit]
  by_cases h : k<98
  · rw [List.getElem?_eq_getElem (by simp only [List.length_ofFn];omega)]
    simp only [Option.getD_some,List.getElem_ofFn]
  rw [List.getElem?_eq_none (by simp only [List.length_ofFn];omega),
    (rightmost a i).2 _ (by omega)]
  rfl

theorem synchronized :
    power (-64*i).toNat (suffix (row a i) (edge i))=power (64*i).toNat (head a >>> 10) := by
  have e := strip_after (record a i) (-64*i).toNat
  have f := strip_after (drop (above a) 10) (64*i).toNat
  rw [row,after,show 64*i+↑(-64*i).toNat=↑(64*i).toNat by omega,forward,
    show edge i-97+↑(-64*i).toNat=0+↑(10:Nat)+↑(64*i).toNat by unfold edge;omega] at e
  exact strip_unique e f

theorem history : branch (suffix (row a i) (edge i)) i=a := by
  rw [branch,synchronized]
  cases a
  · exact decide_eq_false fun e => (show head false >>> 10≠head true >>> 10 by decide) (power_inj e)
  exact decide_eq_true rfl

/-- A second, independent way to recover the ordinary source state
without even looking at the stationary gate. -/
theorem from_suffix :
    state (branch (suffix (row a i) (edge i)) (date (edge i))) (date (edge i))=state a i := by
  rw [show date (edge i)=i by unfold date edge;omega,history]

theorem recover : decode (row a i) (edge i)=state a i := by
  simp only [decode,show date (edge i)=i by unfold date edge;omega,history]
  split
  · have h : i=0 ∨ i=1 ∨ i=2 := by omega
    rw [(station a i h).exact]
    rcases h with rfl|rfl|rfl <;> cases a <;> rfl
  rfl

/-- The same 97 cells above the branch bit. -/
theorem shared :
    suffix (row true i) (edge i) >>> 1=suffix (row false i) (edge i) >>> 1 := by
  apply power_inj (n:=(-64*i).toNat)
  rw [← power_shift,← power_shift,synchronized,synchronized,power_shift,power_shift,
    show head true >>> 10 >>> 1=head false >>> 10 >>> 1 by decide]

/-- At every signed date the history bit sits exactly 97 positions
below the rightmost one. Its polarity can depend on the date. -/
theorem different : row true i (edge i-97)≠row false i (edge i-97) := by
  intro e
  have g : suffix (row true i) (edge i)=suffix (row false i) (edge i) := by
    apply Nat.eq_of_testBit_eq
    intro k
    cases k with
    | zero =>
      rw [← record,← record,Int.natCast_zero,Int.add_zero,e]
    | succ k =>
      have p := congrArg (fun w : Nat => w.testBit k) (shared i)
      dsimp only at p
      rwa [Nat.testBit_shiftRight,Nat.testBit_shiftRight,show 1+k=k+1 by omega] at p
  have t := history true i
  rw [g,history] at t
  contradiction

/-- The same decoder on the ordinary and the two independently
driven rows. In particular the control comparisons are register
comparisons, and use the original absolute edge addresses. -/
theorem alternate (r s : Bool) :
    let x := launch a
    let y := turn x r
    let z := turn y s
    decode x 107=initial a ∧ decode y 171=middle a r ∧ decode z 235=finish a r s := by
  obtain ⟨p,q,g⟩ := measure (ready a) r s
  dsimp only [decode]
  rw [if_pos (by decide),if_pos (by decide),if_pos (by decide),p.exact,q.exact,g.exact]
  exact ⟨rfl,rfl,rfl⟩

private theorem agree {x y : Row} {p : Int} {w : Nat} (h : Strip x p w)
    (g : Strip y p w) : ∀ j≥p, x j=y j := by
  intro j hj
  obtain ⟨k,rfl⟩ : ∃ k : Nat, j=p+k := ⟨(j-p).toNat,by omega⟩
  exact (h k).trans (g k).symm

/-- The high controller, history bit and edge addresses are all
unaffected by either comparison. -/
theorem retained (r s : Bool) :
    (∀ j≥74, turn (launch a) r j=row a 1 j) ∧
    (∀ j≥138, turn (turn (launch a) r) s j=row a 2 j) := by
  rw [row,row,show (64:Int)*1=↑(64:Nat) by decide,show (64:Int)*2=↑(128:Nat) by decide,
    forward,forward,(gates a).2.2.1,(gates a).2.2.2,← terminal]
  have h := drop (intermediate (ready a) r) 138
  have k := drop (endpoint (ready a) r s) 138
  rw [show next a r >>> 138=next a a >>> 138 by clear h k;decide +revert +kernel] at h
  rw [show last a r s >>> 138=last a a a >>> 138 by clear h k;decide +revert +kernel] at k
  exact ⟨agree h (drop (intermediate (ready a) a) 138),
    agree k (drop (endpoint (ready a) a a) 138)⟩

/-- The three bits of the diagnostic history can also be read
separately from the register. The second applied level meets the
AND of the input and the first applied level on its leading ray. -/
theorem log (r s : Bool) :
    let y := turn (launch a) r
    let z := turn y s
    y 74=(!a) ∧ y 72=(!(a ^^ r)) ∧
    z 138=(!a) ∧ z 136=(a ^^ r) ∧ z 72=(s ^^ (a && r)) := by
  have h := intermediate (ready a) r
  have k := endpoint (ready a) r s
  dsimp only
  rw [show turn (launch a) r 74=(next a r).testBit 138 from h 138,
    show turn (launch a) r 72=(next a r).testBit 136 from h 136,
    show turn (turn (launch a) r) s 138=(last a r s).testBit 138 from k 138,
    show turn (turn (launch a) r) s 136=(last a r s).testBit 136 from k 136,
    show turn (turn (launch a) r) s 72=(last a r s).testBit 72 from k 72]
  clear h k
  decide +revert +kernel

end Rule30.Double.Relay
