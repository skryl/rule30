import Rule30.DoubleWideLead

/-!
Read an entire report in six observations of site zero.
The two high digits arrive at offsets 7 and 6. They select a later
sample at offset 3 or 5. The remaining taps are fixed. In particular,
offsets 1 and 2 are never read. This decoder uses nine ticks from
the first sample through the last sample inclusive.
-/
namespace Rule30.Double.Wide

def pick (u v : Bool) : Nat := if u && v then 3 else 5

def six (a8 a7 a6 selected a4 a0 : Bool) : Nat :=
  if a0 && !a8 && (a4 ^^ a6) && selected then a7.toNat+2*a6.toNat else 0

def short (a : Nat → Bool) :=
  six (a 8) (a 7) (a 6) (a (pick (a 7) (a 6))) (a 4) (a 0)

theorem pick_bounds (u v : Bool) : pick u v=3 ∨ pick u v=5 := by
  cases u <;> cases v <;> decide

theorem short_eq {a b : Nat → Bool} (h : ∀ i<9, a i=b i) : short a=short b := by
  rw [short,short,h 8 (by decide),h 7 (by decide),h 6 (by decide),h 4 (by decide),
    h 0 (by decide),h _ (show pick (b 7) (b 6)<9 by have := pick_bounds (b 7) (b 6);omega)]

theorem short_dark {a : Nat → Bool} (e : a 0=false) : short a=0 := by simp [short,six,e]

theorem short_prefix (m : Mask.Table) {d : Nat} {a : Nat → Bool}
    (lt : d<142) (h : ∀ i, d+i<142 → a i=bits m (d+i)) : short a=0 := by
  by_cases f : d%8=0
  · have b : a (pick (a 7) (a 6))=false := by
      have := pick_bounds (a 7) (a 6)
      rw [h _ (by omega),bits_blank m (by omega)]
    simp [short,six,b]
  exact short_dark ((h 0 (by omega)).trans (bits_blank m (by omega)))

private theorem slot_short : ∀ t : Fin 4, ∀ j : Fin 56,
    short (fun i => Pulse.slot t (j.val+i))=if j.val=0 then t.val else 0 := by
  decide +kernel

theorem short_middle (n : Nat) (tag : Nat → Fin 4) {d : Nat} {a : Nat → Bool}
    (l : d<80+64*n) (h : ∀ i, d+i<80+64*n → a i=Pulse.sample n tag (d+i)) :
    short a=scheduled n tag d := by
  by_cases live : d/64≤n
  · by_cases sm : d%64<56
    · have e (i : Nat) (hi : i<9) : a i=Pulse.slot (tag (d/64)) (d%64+i) := by
        rw [h _ (by omega),Pulse.sample,show (d+i)/64=d/64 by omega,if_pos live,
          show (d+i)%64=d%64+i by omega]
      rw [short_eq e]
      simpa only [scheduled,live,and_true] using slot_short (tag (d/64)) ⟨d%64,sm⟩
    have dark : a 0=false := by
      rw [h _ (by omega),Nat.add_zero,Pulse.sample,if_pos live,Pulse.slot_dark _ (by omega)]
    rw [short_dark dark,scheduled,if_neg (by omega)]
  have dark : a 0=false := by rw [h _ (by omega),Nat.add_zero,Pulse.sample,if_neg live]
  rw [short_dark dark,scheduled,if_neg (by omega)]

private theorem shape {a : Nat → Bool} (p : short a≠0) :
    (a 4=true ∧ a 5=true ∧ a 6=false ∧ a 7=true ∧ a 8=false) ∨
    (a 4=false ∧ a 5=true ∧ a 6=true ∧ a 7=false ∧ a 8=false) ∨
    (a 3=true ∧ a 4=false ∧ a 6=true ∧ a 7=true ∧ a 8=false) := by
  unfold short pick at p
  generalize a 7=b, a 6=c at *
  cases b <;> cases c <;> simp [six] at p ⊢
  all_goals
    revert p
    cases a 0 <;> cases a 8 <;> cases a 4 <;> cases a 5 <;> cases a 3 <;> decide

private def possible (v : Fin 4) (d i : Nat) (b : Bool) : Bool :=
  decide (i<d) || (Pulse.slot v (i-d)==b)

set_option synthInstance.maxSize 4096 in
private theorem overlap : ∀ v : Fin 4, ∀ d : Fin 7, v.val≠0 → 0<d.val →
    (possible v d.val 4 true=true → possible v d.val 5 true=true →
      possible v d.val 6 false=true → possible v d.val 7 true=true →
      possible v d.val 8 false=true → 5≤d.val) ∧
    (possible v d.val 4 false=true → possible v d.val 5 true=true →
      possible v d.val 6 true=true → possible v d.val 7 false=true →
      possible v d.val 8 false=true → 6≤d.val) ∧
    (possible v d.val 3 true=true → possible v d.val 4 false=true →
      possible v d.val 6 true=true → possible v d.val 7 true=true →
      possible v d.val 8 false=true → 7≤d.val) := by
  decide +kernel

theorem short_after (w n : Nat) (tag : Nat → Fin 4) (X : Int → Bool)
    (hw : w%512=167) (nz : (tag 0).val≠0)
    (past : ∀ j : Nat, j<9 → X (-↑j)=Pulse.sample n tag j)
    (later : ∀ j : Nat, X ↑j=run (seed w) j 0) (t : Int) (pos : 0<t) :
    short (fun i => X (t-i))=0 := by
  by_cases p : short (fun i => X (t-i))=0
  · exact p
  exfalso
  have ok (i : Nat) (hi : i<9) {b : Bool} (x : X (t-i)=b) :
      possible (tag 0) t.toNat i b=true := by
    unfold possible
    by_cases l : i<t.toNat
    · simp [l]
    rw [show t-(i:Int)= -↑(i-t.toNat:Nat) by omega,past _ (by omega),Pulse.sample,
      show (i-t.toNat)/64=0 by omega,if_pos (Nat.zero_le _),
      show (i-t.toNat)%64=i-t.toNat by omega] at x
    simp [x]
  have at_least (i : Nat) (h : ∀ d : Fin 7, d.val=t.toNat → i≤d.val) (l : i≤7) : ↑i≤t := by
    by_cases s : t<7
    · have := h ⟨t.toNat,by omega⟩ rfl;dsimp only at this;omega
    omega
  have no (i : Nat) (b : X (t-i)=true) (a : X (t-↑(i-1:Nat))=true)
      (l : ↑i≤t) (e : 0<i) : False := by
    let j := (t-i).toNat
    rw [show t-↑i=↑j by unfold j;omega,later] at b
    rw [show t-↑(i-1:Nat)=↑(j+1:Nat) by unfold j;omega,later,Pulse.isolated hw j b] at a
    contradiction
  rcases shape p with ⟨a,b,c,d,e⟩|⟨a,b,c,d,e⟩|⟨a,b,c,d,e⟩
  · refine no 5 b a (at_least _ ?_ (by decide)) (by decide)
    intro j hj
    rw [hj]
    by_cases l : t.toNat<7
    · exact (overlap _ ⟨t.toNat,l⟩ nz (by change 0<t.toNat;omega)).1
        (ok _ (by decide) a) (ok _ (by decide) b) (ok _ (by decide) c)
        (ok _ (by decide) d) (ok _ (by decide) e)
    omega
  · refine no 6 c b (at_least _ ?_ (by decide)) (by decide)
    intro j hj
    rw [hj]
    by_cases l : t.toNat<7
    · exact (overlap _ ⟨t.toNat,l⟩ nz (by change 0<t.toNat;omega)).2.1
        (ok _ (by decide) a) (ok _ (by decide) b) (ok _ (by decide) c)
        (ok _ (by decide) d) (ok _ (by decide) e)
    omega
  · refine no 7 d c (at_least _ ?_ (by decide)) (by decide)
    intro j hj
    rw [hj]
    by_cases l : t.toNat<7
    · exact (overlap _ ⟨t.toNat,l⟩ nz (by change 0<t.toNat;omega)).2.2
        (ok _ (by decide) a) (ok _ (by decide) b) (ok _ (by decide) c)
        (ok _ (by decide) d) (ok _ (by decide) e)
    omega

end Rule30.Double.Wide
