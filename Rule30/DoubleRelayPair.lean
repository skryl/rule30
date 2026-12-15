import Rule30.DoubleRelayPairTimeline

/-!
One physical first debit decides whether this trajectory ever
reports simultaneous zero. A single-cell change to the enable
at tick 1 removes the event on the unit input. The two executions
have the same final signed amounts and different event histories.
-/
namespace Rule30.Double.Relay.Pair
open Rotor Rotor.Front.Pair.Compass Ruler
open Switch (Strip)

variable (a : Bool)

private theorem pulse {x : Row} {r : Bool} (e : run x 1 9=r) :
    Pulse.drive x r=run x 1 := by
  funext j
  by_cases b : j=9
  · subst j;exact e.symm
  rw [Pulse.drive,if_neg b];rfl

private theorem absent {x : Row} (h : Report x 0) : ¬both.fires x := by
  rw [both.signal,h.1];decide

/-- Keep the first gate output at level r and leave every later
cell untouched. This describes every possible detector tick. -/
theorem response (r : Bool) (t : Nat) :
    both.fires (run (Pulse.drive (launch a) r) t) ↔ a=false ∧ r=true ∧ t=63 := by
  let x := launch a
  let y := turn x r
  let s := a || !r
  have g : run y 1 9=s := (recycle (ready a) r).1
  have d : Pulse.drive y s=run y 1 := pulse g
  have u : turn y s=run y 64 := by rw [turn,d,← run_add]
  by_cases l : t<63
  · have h := (between (ready a) r s t l).1
    exact iff_of_false (absent h) (by omega)
  by_cases e : t=63
  · subst t
    simpa using (control (ready a) r s).2.2.2.2.2.1
  have miss : ¬both.fires (run (Pulse.drive (launch a) r) t) := by
    by_cases p : t<127
    · have h : Report (run (Pulse.drive y s) (t-64)) 0 :=
        (between (ready a) r s (t-64) (by omega)).2
      rw [d,← run_add] at h
      rw [show t=63+(1+(t-64)) by omega,run_add]
      exact absent h
    by_cases b : t=127
    · have h : Report (turn y s) (finish a r s).tag := (measure (ready a) r s).2.2.report
      rw [u] at h
      rw [b,show 127=63+64 by decide,run_add,both.signal]
      change signal (run y 64)≠3
      rw [h.1,ne_eq,State.tag_three]
      simp [finish]
    have h : Report (run (turn y s) (t-127)) 0 := silent a r s (by omega)
    rw [u] at h
    rw [show t=63+64+(t-127) by omega,run_add,run_add]
    exact absent h
  exact iff_of_false miss (by omega)

/-- Even the *eventual* fixed detector depends on this single gate
cell. The edited row is the ordinary tick-1 row with just site 9 flipped. -/
theorem decisive :
    both.eventually (run (launch false) 1) ∧
    ¬both.eventually (Switch.flip (run (launch false) 1) 9) := by
  have b := (gates false).1
  have e : Switch.flip (run (launch false) 1) 9=Pulse.drive (launch false) false := by
    funext j
    by_cases p : j=9
    · subst j
      rw [Switch.flip,if_pos rfl,b]
      rfl
    rw [Switch.flip,if_neg p,Pulse.drive,if_neg p]
    rfl
  rw [e,← pulse b]
  refine ⟨⟨63,(response false true 63).mpr ⟨rfl,rfl,rfl⟩⟩,?_⟩
  rintro ⟨t,h⟩
  exact Bool.noConfusion ((response false false t).mp h).2.1

/-- The input parity is the lowest bit in the last 90 cells. -/
def suffix (x : Row) (e : Int) :=
  Watched.pack (List.ofFn fun k : Fin 90 => x (e-89+k.val))

def history (x : Row) (e : Int) :=
  let i := date e
  decide (power (-64*i).toNat (suffix x e)=power (64*i).toNat (head true >>> 18))

def decode (x : Row) (e : Int) :=
  let i := date e
  let q := state (history x e) i
  if 0≤i ∧ i≤2 then {q with c:=amount x} else q

variable (i : Int)

theorem record : Strip (row a i) (edge i-89) (suffix (row a i) (edge i)) := by
  intro k
  rw [suffix,Watched.pack_bit]
  by_cases h : k<90
  · rw [List.getElem?_eq_getElem (by simp only [List.length_ofFn];omega)]
    simp only [Option.getD_some,List.getElem_ofFn]
  rw [List.getElem?_eq_none (by simp only [List.length_ofFn];omega),
    (rightmost a i).2 _ (by omega)]
  rfl

theorem branch : history (row a i) (edge i)=a := by
  have e := strip_after (record a i) (-64*i).toNat
  have f := strip_after (drop (above a) 18) (64*i).toNat
  rw [row,after,show 64*i+↑(-64*i).toNat=↑(64*i).toNat by omega,forward,
    show edge i-89+↑(-64*i).toNat=0+↑(18:Nat)+↑(64*i).toNat by unfold edge;omega] at e
  have h : power (-64*i).toNat (suffix (row a i) (edge i))=
      power (64*i).toNat (head a >>> 18) := strip_unique e f
  simp only [history,show date (edge i)=i by unfold date edge;omega,h]
  cases a
  · exact decide_eq_false fun g =>
      (show head false >>> 18≠head true >>> 18 by decide) (power_inj g)
  exact decide_eq_true rfl

theorem recover : decode (row a i) (edge i)=state a i := by
  simp only [decode,branch,show date (edge i)=i by unfold date edge;omega]
  split
  · rw [(station a i (by omega)).exact]
  rfl

/-- The same source decoder reads each independently driven result. -/
theorem alternate (r s : Bool) :
    let x := launch a
    let y := turn x r
    let z := turn y s
    decode x 107=initial a ∧ decode y 171=middle a r ∧ decode z 235=finish a r s := by
  obtain ⟨_,v,w⟩ := measure (ready a) r s
  dsimp only
  refine ⟨(recover a 0).trans (at_zero a),?_,?_⟩
  · dsimp only [decode]
    rw [if_pos (by decide),v.exact]
    cases history (turn (launch a) r) 171 <;> rfl
  dsimp only [decode]
  rw [if_pos (by decide),w.exact]
  rfl

/-- The two applied levels are preserved even when different
gate histories give the same final C and marker. -/
theorem log (r s : Bool) :
    let y := turn (launch a) r
    let z := turn y s
    y 82=(!a) ∧ y 72=(!(a ^^ r)) ∧
    z 146=a ∧ z 136=(a ^^ r) ∧ z 72=(!s) := by
  have h : Strip (turn (launch a) r) (-64) (next a r) := moved (m:=128) (ready a) r
  have k : Strip (turn (turn (launch a) r) s) 0 (last a r s) := moved (m:=64) h s
  dsimp only
  rw [show turn (launch a) r 82=(next a r).testBit 146 from h 146,
    show turn (launch a) r 72=(next a r).testBit 136 from h 136,
    show turn (turn (launch a) r) s 146=(last a r s).testBit 146 from k 146,
    show turn (turn (launch a) r) s 136=(last a r s).testBit 136 from k 136,
    show turn (turn (launch a) r) s 72=(last a r s).testBit 72 from k 72]
  clear h k
  decide +revert +kernel

theorem select : enabled (row a i)=true ↔ (state a i).b=0 := by
  by_cases h : (state a i).tag=0
  · have g : marked (row a i)≠true := fun e =>
      (report a i).2.mp ((marked.iff _).mp e) h
    simp [enabled,g,(State.tag_eq_zero _ |>.mp h).1]
  obtain ⟨e,g⟩ := (report a i).enabled h
  rw [enabled,← State.tag_b,← g,(marked.iff _).mpr e]
  cases u : row a i 9 <;> cases v : row a i 10 <;> simp [flags,u,v]

theorem active : (state a i).b=0 ↔ i=0 ∨ i=1 := by
  rw [(compared a i).2.1,Relay.active]

theorem gate_debit : spendC (row a i) (position i)=debit (state a i) := by
  simp only [spendC,debit,select]
  split
  · rename_i h
    exact (station a i (by rw [active] at h;omega)).gate h
  have b := (Mask.command unmasked (upper (Relay.state true i)) (controller a i)).1
  rw [b,State.p,State.p,(compared a i).2.1,upper];split <;> rfl

/-- The C tap has the opposite polarity before the station for the
unit input. The correction is read from the same moving suffix. -/
def parityC (x : Row) (e : Int) (p : Fin 16) :=
  let i := date e
  if enabled x then x 18 else
    frame x (Mask.delay unmasked p) (position i) ^^ (decide (i<0) && !history x e)

theorem parities : row a i (position i+1)=(state a i).p ∧
    parityC (row a i) (edge i) (state a i).a=(state a i).q := by
  obtain ⟨b,c,_⟩ := Mask.command unmasked (upper (Relay.state true i)) (controller a i)
  obtain ⟨p,h,k,l⟩ := compared a i
  constructor
  · rw [b,State.p,State.p,h,upper];split <;> rfl
  simp only [parityC,select,branch,show date (edge i)=i by unfold date edge;omega]
  split
  · rename_i hb
    exact (station a i (by rw [active] at hb;omega)).parity
  rename_i hb
  rw [h] at hb
  rw [upper,if_neg hb] at c
  rw [p,c]
  by_cases hi : i<0
  · rw [decide_eq_true hi,Bool.true_and,k hi]
  rw [decide_eq_false hi,Bool.false_and,Bool.xor_false,l (by rw [Relay.active] at hb;omega)]

theorem physical :
    run (row a i) 64=row a (i+1) ∧
    (state a (i+1)).a=State.down (state a i).a ∧
    (state a (i+1)).b=(state a i).b-(spendB (row a i) (position i)).toNat ∧
    (state a (i+1)).c=(state a i).c-(spendC (row a i) (position i)).toNat := by
  have e := (Mask.command unmasked (upper (Relay.state true i)) (controller a i)).2.2.2.1
  rw [show (upper (Relay.state true i)).a=(Relay.state true i).a by rw [upper];split <;> rfl,
    ← (compared a i).1] at e
  rw [step,spendB,e,gate_debit]
  refine ⟨step_row a i,rfl,?_,rfl⟩
  by_cases h : (state a i).a=0 <;> simp [command,State.next,h]

theorem joint (z : Int) : both.fires (atTick a z) ↔ a=false ∧ z=64 := by
  rw [both.signal,(track a z).1,value]
  split
  · rename_i h
    rw [State.tag_three,active]
    by_cases p : z/64=0 ∨ z/64=1
    · rcases p with e|e <;> rw [e] <;> cases a <;>
        simp [at_zero,at_one,middle,initial] <;> omega
    omega
  omega

theorem times (n t : Nat) :
    both.fires (run (row a (-32*n)) t) ↔ a=false ∧ t=2048*n+64 := by
  rw [row,after,joint]
  exact and_congr_right (fun _ => by omega)

theorem joint_now : both.fires (row a i) ↔ done (state a i) := by
  rw [both.signal,(report a i).1,State.tag_three];rfl

def simulation : Simulation command done both where
  Rel s x := ∃ a i, s=state a i ∧ x=row a i
  finish := by
    rintro _ _ ⟨a,i,rfl,rfl⟩ h
    exact ⟨0,(joint_now a i).mpr h⟩
  advance := by
    rintro _ _ ⟨a,i,rfl,rfl⟩ h
    refine ⟨64,by decide,⟨a,i+1,(step a i).symm,step_row a i⟩,?_⟩
    intro j hj u
    rw [row,after,joint] at u
    apply h
    rw [← joint_now,row,joint]
    exact ⟨u.1,by omega⟩

theorem halts : Halts command done (state a i) ↔ both.eventually (row a i) :=
  simulation.correct ⟨a,i,rfl,rfl⟩

end Rule30.Double.Relay.Pair
