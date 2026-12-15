import Rule30.DoubleRelayPairRows

/-!
Signed histories for the common unit/two-unit program. At date 1
these join the earlier pair of source histories. All rays above
the parity input agree with the original C=2 controller.
-/
namespace Rule30.Double.Relay.Pair
open Rotor Rotor.Front.Pair.Compass Ruler
open Switch (Strip)

variable (a : Bool)

def state (i : Int) := if i≤0 then (Relay.state false i).shift 0 (initial a).c
  else Relay.state a i

theorem at_zero : state a 0=initial a := by cases a <;> decide
theorem at_one : state a 1=middle a true := by cases a <;> decide
theorem at_two : state a 2=finish a true a := by cases a <;> decide

theorem early (n : Nat) :
    state a (-32*n)=⟨0,30*(n:Int),16*(n:Int)+1+a.toNat⟩ := by
  rw [state,if_pos (by omega),Relay.early]
  simp only [State.shift,initial,Bool.toNat]
  cases a <;> simp <;> omega

theorem past (i : Int) (hi : i<0) : 0<(state a i).b ∧ 0<(state a i).c := by
  have h := positive false i hi
  rw [state,if_pos (by omega)]
  simp only [State.shift,initial]
  omega

theorem step (i : Int) : state a (i+1)=command (state a i) := by
  by_cases p : i<0
  · have b : (state a i).b≠0 := by have := past a i p;omega
    have h : (Relay.state false i).b≠0 := by have := positive false i p;omega
    have e : command (state a i)=Mask.step unmasked (state a i) := by
      simp [command,debit,Mask.step,unmasked,b]
    have f : command (Relay.state false i)=Mask.step unmasked (Relay.state false i) := by
      simp [command,debit,Mask.step,unmasked,h]
    rw [e,state,state,if_pos (by omega),if_pos (by omega),advance_state,f,Mask.shift_step]
  by_cases e : i=0
  · subst i
    cases a <;> decide
  rw [state,state,if_neg (by omega),if_neg (by omega),advance_state]

/-- The high port records the same phase and B. Before the station
the C parity for the unit input is the complement of its high tap. -/
theorem compared (i : Int) :
    (state a i).a=(Relay.state true i).a ∧ (state a i).b=(Relay.state true i).b ∧
    (i<0 → (state a i).q=((Relay.state true i).q ^^ !a)) ∧
    (2≤i → state a i=Relay.state true i) := by
  by_cases p : i≤0
  · rw [state,if_pos p,Relay.state,Relay.state,if_pos p,if_pos p,
      show Relay.initial true=(Relay.initial false).shift 0 2 from rfl,Mask.atTime_shift]
    cases a <;> simp [State.shift,State.q,initial] <;> try omega
    refine ⟨fun _ => Bool.eq_iff_iff.mpr ?_,by omega⟩
    simp;omega
  rw [state,if_neg p]
  by_cases e : i=1
  · subst i;cases a <;> decide
  rw [Relay.state,Relay.state,if_neg p,if_neg p,if_neg e,if_neg e]
  exact ⟨rfl,rfl,fun h => by omega,fun _ => rfl⟩

def atTick (z : Int) := world (last a true a) (z-128)
def row (i : Int) := atTick a (64*i)
def value (z : Int) := if z%64=0 then (state a (z/64)).tag else 0

theorem after (z : Int) (t : Nat) : run (atTick a z) t=atTick a (z+t) := by
  rw [atTick,world.after,atTick,show z-128+↑t=z+↑t-128 by omega]

theorem start : atTick a 0=launch a := rfl

theorem forward (t : Nat) : atTick a ↑t=run (launch a) t := by
  rw [← start,after,Int.zero_add]

theorem step_row (i : Int) : run (row a i) 64=row a (i+1) := by
  rw [row,after,row,show 64*i+↑(64:Nat)=64*(i+1) by omega]

theorem forever (i : Int) (n : Nat) : run (row a i) (64*n)=row a (i+n) := by
  rw [row,after,row,show 64*i+↑(64*n:Nat)=64*(i+↑n) by omega]

theorem left (i : Int) : Four.Signed.West (row a i) (Borrow.cut (i-2)+64*(i-2)) := by
  rw [row,atTick,show 64*i-128=64*(i-2) by omega]
  exact world.west _ _

theorem station (i : Int) (h : i=0 ∨ i=1 ∨ i=2) :
    Reading (row a i) (state a i) := by
  obtain ⟨u,v,w⟩ := measure (ready a) true a
  rcases h with rfl|rfl|rfl
  · rw [at_zero]
    exact u
  · rw [row,show (64:Int)*1=↑(64:Nat) by decide,forward,(gates a).2.2.1,at_one]
    exact v
  rw [row,show (64:Int)*2=↑(128:Nat) by decide,forward,(gates a).2.2.2,at_two]
  exact w

theorem shared (z : Int) : ∀ j≥z+19, atTick a z j=Relay.atTick true z j := by
  have x : Strip (atTick a 0) 19 (Relay.head true >>> 19) := by
    rw [← show head a >>> 19=Relay.head true >>> 19 by cases a <;> decide]
    exact drop (above a) 19
  have y : Strip (Relay.atTick true 0) 19 (Relay.head true >>> 19) := by
    rw [Relay.start]
    exact drop (Relay.above _) 19
  intro j hj
  obtain ⟨k,rfl⟩ : ∃ k : Nat, j=z+19+↑k := ⟨(j-z-19).toNat,by omega⟩
  by_cases h : 0≤z
  · obtain ⟨n,rfl⟩ : ∃ n : Nat, z=↑n := ⟨z.toNat,by omega⟩
    have e := (strip_after x n k).trans (strip_after y n k).symm
    rwa [after,Relay.after,Int.zero_add,show 19+(n:Int)=n+19 by omega] at e
  obtain ⟨u,p⟩ := world.strip (last a true a) (z-128) (z+19)
  obtain ⟨v,q⟩ := world.strip (Relay.last true true true) (z-128) (z+19)
  change Strip (atTick a z) (z+19) u at p
  change Strip (Relay.atTick true z) (z+19) v at q
  have e := strip_after p (-z).toNat
  have f := strip_after q (-z).toNat
  rw [after,show z+↑(-z).toNat=0 by omega,show z+19+↑(-z).toNat=19 by omega] at e
  rw [Relay.after,show z+↑(-z).toNat=0 by omega,show z+19+↑(-z).toNat=19 by omega] at f
  rw [power_inj ((strip_unique e x).trans (strip_unique f y).symm)] at p
  exact (p k).trans (q k).symm

theorem controller (i : Int) :
    Strip (row a i) (position i) (port (Relay.state true i)) := by
  intro k
  rw [row,shared a _ _ (by unfold position;omega)]
  exact Relay.controller _ _ _

theorem rightmost (i : Int) : row a i (edge i)=true ∧ ∀ j>edge i, row a i j=false := by
  rw [row,shared a _ _ (by unfold edge;omega)]
  refine ⟨(Relay.rightmost _ _).1,?_⟩
  intro j hj
  rw [shared a _ _ (by unfold edge at hj;omega)]
  exact (Relay.rightmost _ _).2 j hj

private def prior := if a then 0x93840127bb58c882aaaaaaab95a else 0x93840127bb58c882aaaaaac4a41

private theorem past_test : power 18 (prior a)=head a ∧
    ∀ k : Fin 18, (power k.val (prior a) >>> (18-k.val))%512≠167 := by
  decide +revert +kernel

private theorem earlier (z : Int) (h : z<0) : Report (atTick a z) 0 := by
  apply Report.absent
  by_cases l : z< -18
  · intro hit
    have p : Four.Signed.alarm.fires (Relay.atTick true z) := by
      rw [Four.Signed.alarm.iff] at hit ⊢
      intro i hi
      rw [← shared a _ _ (by omega)]
      exact hit i hi
    have g := (Relay.track _ _).2.mp p
    rw [Relay.value] at g
    split at g
    · have v := positive true (z/64) (by omega)
      exact g ((State.tag_eq_zero _).mpr ⟨by omega,by omega⟩)
    exact g rfl
  obtain ⟨u,p⟩ := world.strip (last a true a) (-18-128) (-18)
  change Strip (atTick a (-18)) (-18) u at p
  have e := strip_after p 18
  rw [after,show (-18:Int)+↑(18:Nat)=0 by decide,start] at e
  have g := strip_unique e (above a)
  rw [← (past_test a).1] at g
  rw [power_inj g] at p
  let n := (z+18).toNat
  have d := drop (strip_after p n) (18-n)
  rw [after,show -18+(n:Int)=z by unfold n;omega,
    show z+↑(18-n:Nat)=0 by unfold n;omega] at d
  rw [alarm_word d]
  exact (past_test a).2 ⟨n,by unfold n;omega⟩

private theorem finite :
    ∀ i : Fin 129, Guard.Match (power i.val (input a) >>> (128-i.val)) (value a ↑i.val) := by
  unfold Guard.Match
  decide +revert +kernel

theorem aligned (i : Int) : value a (64*i)=(state a i).tag := by
  rw [value,if_pos (by omega),show 64*i/64=i by omega]

theorem track (z : Int) : Report (atTick a z) (value a z) := by
  by_cases p : z<0
  · have h : value a z=0 := by
      have := past a (z/64) (by omega)
      rw [value]
      split
      · rw [State.tag_eq_zero];omega
      rfl
    rw [h]
    exact earlier a z p
  by_cases f : 128<z
  · have h : value a z=0 := by
      rw [value]
      split
      · have e := negative a (z/64) (by omega)
        rw [State.tag_eq_zero,state,if_neg (by omega)]
        omega
      rfl
    rw [h,atTick,show z-128=↑(z-128).toNat by omega,world.pos,← terminal]
    exact silent a true a (by omega)
  obtain ⟨n,rfl⟩ : ∃ n : Nat, z=↑n := ⟨z.toNat,by omega⟩
  have e := drop (strip_after (ready a) n) (128-n)
  rw [show -128+(n:Int)+↑(128-n:Nat)=0 by omega] at e
  rw [forward]
  exact report_word e (finite a ⟨n,by omega⟩)

theorem report (i : Int) : Report (row a i) (state a i).tag := by
  rw [row,← aligned]
  exact track _ _

end Rule30.Double.Relay.Pair
