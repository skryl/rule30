import Rule30.DoubleShort

/-!
Lower bounds at a fixed reporting tick for the stored compiler.
On one forward launch the same eight samples occur before the
program and at a report of C alone. The last seven also coincide
with a joint report. A second pair of launches witnesses the
necessity of at least six taps in a window of eight ticks.
-/
namespace Rule30.Double.Stored.Sharp
open Mask
open Rotor.Front.Pair.Compass.Four (sweep)

def table (i : Fin 16) : Bool := (0x2400:Nat).testBit i.val
def primary : State := ⟨2,5,3⟩
private def second : State := ⟨13,5,2⟩
private def third : State := ⟨0,4,2⟩

/-- Current reading first, terminating at tick t of the warm launch. -/
def window (width : Nat) (s : State) (t : Nat) (i : Fin width) :=
  run (warm table s) (t-i.val) 0

def label (s : State) (t : Nat) := value table s (↑t-64)

private def word (v : Nat) (i : Fin 8) := v.testBit i.val

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
private theorem dates :
    first table primary=4 ∧ first table second=4 ∧ first table third=4 := by
  decide +kernel

private def lead (s : State) (t : Nat) : Bool :=
  if t≤112 then (sweep 1 (code table s) (48-(112-t))).testBit (112-t) else false

/-- For these launches the controller ends at tick 112. The next
seven positions are blank independently of the first stored bit. -/
private theorem controller (s : State) (date : first table s=4) (t : Nat)
    (a : 85≤t) (b : t<120) : run (warm table s) t 0=lead s t := by
  have c := span_eq table s
  have g : (stored table).gap table s=208+64*span table s := by
    rw [Compiler.gap,show (stored table).padding=2 by rfl,
      show (stored table).panel.extra=0 by rfl]
    omega
  rw [warm_at,lead]
  split
  · rename_i l
    let r := 112-t
    have h : r<28 := by unfold r;omega
    rw [show (↑t:Int)-64-64*last table s= -↑((stored table).gap table s+r:Nat)
      by unfold r;omega,early_sample,if_pos h,show 1968-r=64*30+(48-r) by omega,
      power_plus,power_sweep,power_sweep,code_steps,← atTime_nat,atTime_add]
    have start : (stored table).origin table s=2 := by
      change first table s-2=2
      omega
    rw [start,show (2:Int)+↑(30:Nat)=↑(32:Nat) by decide,atTime_nat,← code_steps,
      show 64*32=2048 by decide,code_period]
  rename_i l
  let j := 240-t
  have lt : j<128 := by unfold j;omega
  rw [show (↑t:Int)-64-64*last table s= -↑(distance table s+j:Nat)
      by unfold j distance;omega,prefix_sample _ _ lt,Pulse.bits_blank _ (by unfold j;omega)]

private theorem lead_word (s : State) (date : first table s=4) (t v : Nat)
    (a : 92≤t) (b : t<120) (ok : ∀ i : Fin 8, lead s (t-i.val)=v.testBit i.val) :
    window 8 s t=word v := by
  funext i
  exact (controller s date _ (by omega) (by omega)).trans (ok i)

private theorem report_word (n d : Nat) (j : Fin 4) (v : Nat) (sm : d<57)
    (r : (atTime table primary ↑n).tag=j.val) (nz : j.val≠0)
    (ok : ∀ i : Fin 8, Pulse.slot j (d+i.val)=v.testBit i.val) :
    window 8 primary (64*n+64-d)=word v := by
  have h := bounds (m:=table) (s:=primary) (t:=↑n) (r.symm ▸ nz)
  have e := span_eq table primary
  let k := (last table primary-↑n).toNat
  have le : k≤span table primary := by unfold k;omega
  have tg : tags table primary k=j := by
    apply Fin.ext
    change (atTime table primary (last table primary-↑k)).tag=j.val
    rw [show last table primary-↑k=↑n by unfold k;omega]
    exact r
  funext i
  have l : 64*k+(d+i.val)<distance table primary := by unfold distance;omega
  rw [window,warm_at,show (↑(64*n+64-d-i.val:Nat):Int)-64-64*last table primary=
    -↑(64*k+(d+i.val):Nat) by unfold k;omega,sample _ _ l,Pulse.sample_at _ le (by omega),tg]
  exact ok i

private theorem alias_word : window 8 primary 111=word 105 :=
  lead_word primary dates.1 111 105 (by decide) (by decide) (by decide +kernel)

private theorem second_report : window 8 primary 320=word 105 :=
  report_word 4 0 2 105 (by decide) (by decide +kernel) (by decide) (by decide)

private theorem joint_report : window 8 primary 448=word 233 :=
  report_word 6 0 3 233 (by decide) (by decide +kernel) (by decide) (by decide)

theorem collision :
    window 8 primary 111=window 8 primary 320 ∧
    window 7 primary 320=window 7 primary 448 ∧
    label primary 111=0 ∧ label primary 320=2 ∧ label primary 448=3 := by
  refine ⟨alias_word.trans second_report.symm,?_,by decide +kernel⟩
  funext i
  let k : Fin 8 := ⟨i.val,by omega⟩
  have same : ∀ i : Fin 7, (105:Nat).testBit i.val=(233:Nat).testBit i.val := by decide
  exact (congrFun second_report k).trans ((same i).trans (congrFun joint_report.symm k))

/-- No stateless rule from the most recent eight ticks can recover
both flags at every tick, even for one known initial condition. -/
theorem no_eight (f : (Fin 8 → Bool) → Nat) :
    ¬∀ t, 8≤t → f (window 8 primary t)=label primary t := by
  intro h
  obtain ⟨e,_,a,b,_⟩ := collision
  have p := h 111 (by decide)
  rw [e,h 320 (by decide),a,b] at p
  contradiction

/-- Joint zero needs at least eight ticks if the window ends now. -/
theorem no_seven (f : (Fin 7 → Bool) → Bool) :
    ¬∀ t, 8≤t → (f (window 7 primary t)=true ↔ label primary t=3) := by
  intro h
  obtain ⟨_,e,_,a,b⟩ := collision
  have p := (h 448 (by decide)).mpr b
  rw [← e] at p
  have q := (h 320 (by decide)).mp p
  omega

private def choose (a b c d e f g h : Bool) (i : Fin 8) :=
  [a,b,c,d,e,f,g,h].getD i.val false

private theorem all_choices (P : (Fin 8 → Bool) → Prop)
    (ok : ∀ a b c d e f g h, P (choose a b c d e f g h)) (p : Fin 8 → Bool) : P p := by
  have e : p=choose (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) (p 6) (p 7) := by
    funext i
    have : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  rw [e]
  exact ok ..

private def differs (p : Fin 8 → Bool) (v : Nat) :=
  ¬∀ i, p i=true → word 233 i=word v i

private instance (p : Fin 8 → Bool) (v : Nat) : Decidable (differs p v) := by
  unfold differs
  infer_instance

set_option maxRecDepth 4000 in
set_option maxHeartbeats 5000000 in
private theorem needed (p : Fin 8 → Bool) :
    differs p 232 → differs p 235 → differs p 225 → differs p 253 →
    differs p 217 → differs p 141 → differs p 105 → 6≤(List.finRange 8).countP p := by
  revert p
  apply all_choices
  decide +kernel

/-- A detector may be any Boolean function. If it depends only on a
fixed subset of these eight positions, it must use at least six. -/
theorem six_required (p : Fin 8 → Bool) (f : (Fin 8 → Bool) → Bool)
    (uses : ∀ x y, (∀ i, p i=true → x i=y i) → f x=f y)
    (correct : ∀ s t, 8≤t → (f (window 8 s t)=true ↔ label s t=3)) :
    6≤(List.finRange 8).countP p := by
  have distinguish (s : State) (t v : Nat) (l : 8≤t)
      (r : window 8 s t=word v) (h : label s t≠3) : differs p v := by
    intro e
    have q := (correct primary 448 (by decide)).mpr collision.2.2.2.2
    rw [joint_report,uses _ _ e,← r] at q
    exact h ((correct s t l).mp q)
  apply needed
  · exact distinguish second 115 _ (by decide)
      (lead_word second dates.2.1 115 232 (by decide) (by decide) (by decide +kernel))
      (by decide)
  · exact distinguish primary 442 _ (by decide)
      (report_word 6 6 3 235 (by decide) (by decide +kernel) (by decide) (by decide))
      (by decide)
  · exact distinguish primary 314 _ (by decide)
      (report_word 4 6 2 225 (by decide) (by decide +kernel) (by decide) (by decide))
      (by decide)
  · exact distinguish primary 439 _ (by decide)
      (report_word 6 9 3 253 (by decide) (by decide +kernel) (by decide) (by decide))
      (by decide)
  · exact distinguish primary 103 _ (by decide)
      (lead_word primary dates.1 103 217 (by decide) (by decide) (by decide +kernel))
      (by decide)
  · exact distinguish third 110 _ (by decide)
      (lead_word third dates.2.2 110 141 (by decide) (by decide) (by decide +kernel))
      (by decide)
  · exact distinguish primary 320 _ (by decide) second_report (by decide +kernel)

end Rule30.Double.Stored.Sharp
