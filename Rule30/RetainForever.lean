import Rule30.RetainGap

/-!
At every sufficiently deep tap, one fixed pair of phases works for
every burst and every assignment of the bits. On a single unedited
orbit, unboundedly many taps even share the same two absolute phases.
The programmed row may place any address and two bits at one chosen
write by changing only the corresponding three initial sites.
-/
namespace Rule30.Rotor.Retain
open Ruler

abbrev entry (x : Row) (p : Nat) (s : Slot) (m : Nat) :=
  frame (epoch x p m) s.get
abbrev command (x : Row) (p : Nat) (s : Slot) (m : Nat) :=
  frame (epoch x p m) s.put

variable {x y : Row} {j : Int} {p t i : Nat} {s : Slot}

theorem Station.receipt (h : Station x j p s) (y : Row) (m : Nat) :
    frame (frame (command y p s m) s.duration) (s.gap p)=entry y p s (m+1) := by
  rw [entry,command,next,← add,← add,← add,← Nat.add_assoc,show s.put+s.duration=s.endTime by rfl,h.budget]

theorem Station.flip (h : Station x j p s) (e : Above y x j) (m : Nat) :
    entry y p s (m+1) j=(!entry y p s m j) := by
  have a : Rightmost (epoch y p (m+1)) (epoch y p m) j := by
    have k := later h.edge e m
    obtain ⟨z,v⟩ := propagate h.edge k
    rw [next]
    refine ⟨?_,z.thenEq k.symm⟩
    have u := congrArg Triple.addr v
    simp only [reg,Flux.run] at u
    rw [u];simp
  have z := (front a s.get).1
  exact (show ∀ a b : Bool, a≠b → a=(!b) by decide) _ _ z

/-- An infinite sequence of real writes. At each visit the read uses
exactly the preceding outputs. The next selective write addresses the
opposite data cell. No additional hypotheses are required on that
cell's value. -/
theorem Station.every (h : Station x j p s) (e : Above y x j) (m : Nat) :
    let a := reg (command y p s m) j
    let b := reg (frame (command y p s m) s.duration) j
    let q := entry y p s (m+1)
    let c := reg (command y p s (m+1)) j
    b=a.write ∧ reg q j=b ∧
    reg (frame q 80) j=⟨!a.addr,a.low,a.high⟩ ∧
    (q (j-3) ^^ frame q 80 (j-3))=b.selected ∧ c.addr=(!a.addr) := by
  have right (r : Nat) : Above (command y p s r) (frame x s.put) j :=
    (later h.edge e r).after _
  have path := h.path (right m)
  dsimp only at path
  rw [h.receipt] at path
  obtain ⟨w,r,a,b⟩ := path
  have eq (u : Triple) : u.write.selected=(!u.selected) := by
    rcases u with ⟨g,l,h⟩;decide +revert +kernel
  have addr (k : Nat) : entry y p s (k+1) j=command y p s k j := by
    have v := (h.path (right k)).2.1
    rw [h.receipt] at v
    exact congrArg Triple.addr v
  dsimp only
  rw [w,eq]
  refine ⟨rfl,r,a,b,?_⟩
  change command y p s (m+1) j=(!command y p s m j)
  rw [← addr (m+1),h.flip e (m+1),addr m]

/-- Any number of earlier reads and writes is allowed before the
diagnostic. It can replace the entire written triple at once. -/
theorem Station.test (h : Station x j p s) (e : Above y x j) (m : Nat)
    {z : Row} (same : Above z (frame (command y p s m) s.duration) j) :
    let q := frame z (s.gap p)
    reg q j=reg z j ∧ signal q (j+1) ∧
    reg (frame q 80) j=(reg z j).read ∧
    (q (j-3) ^^ frame q 80 (j-3))=(reg z j).selected := by
  apply h.consume
  rw [Slot.endTime,add]
  exact same.thenEq (((later h.edge e m).after s.put).after s.duration)

theorem at_depth (far : threshold 5≤i) {s : Slot}
    (clock : Fits (action (sample i) (atSite i) (2^i)) s) :
    Station (sample i) (atSite i) (2^i) s := by
  refine ⟨sample_power far,sample_edge i,clock,?_⟩
  have := Nat.lt_two_pow_self (n:=i)
  unfold threshold at far;omega

theorem each (far : threshold 5≤i) :
    ∃ s, Station (sample i) (atSite i) (2^i) s := by
  obtain ⟨s,h⟩ := hasClock (action (sample i) (atSite i) (2^i))
  exact ⟨s,at_depth far h⟩

/-- Program three independent register cells at the specified write.
The two phases and the right exterior remain unchanged at every epoch. -/
theorem prepare (i : Nat) (s : Slot) (m : Nat) (a : Triple) :
    let j := atSite i
    ∃ w, (∀ k, k<j-2 ∨ j<k → w k=start k) ∧
      Above (frame w (startTime i)) (sample i) j ∧
      reg (command (frame w (startTime i)) (2^i) s m) j=a := by
  let j := atSite i
  let target : Row := fun k => if k=j then a.addr else if k=j-1 then a.low else a.high
  obtain ⟨w,v,bits⟩ := load start (j+1) (startTime i+(2^i*m+s.put)) 3 target
  have e : Above w start j := fun _ hk => v _ (.inr (by omega))
  refine ⟨w,fun k hk => v _ (by change k<j-2 ∨ j<k at hk;omega),e.after _,?_⟩
  change reg (command (frame w (startTime i)) (2^i) s m) j=a
  rw [command,epoch,← add,← add,reg]
  rw [bits _ (by omega) (by omega),bits _ (by omega) (by omega),bits _ (by omega) (by omega)]
  simp [target,show j-1≠j by omega,show j-2≠j by omega,show j-2≠j-1 by omega]

private theorem frequent (f : Nat → Nat) (n : Nat) (b : ∀ i, f i≤n) :
    ∃ k, ∀ d, ∃ i, d≤i ∧ f i=k := by
  induction n generalizing f with
  | zero => exact ⟨0,fun d => ⟨d,Nat.le_refl _,Nat.eq_zero_of_le_zero (b _)⟩⟩
  | succ n ih =>
    by_cases a : ∀ d, ∃ i, d≤i ∧ f i=n+1
    · exact ⟨_,a⟩
    obtain ⟨d,u⟩ := Classical.not_forall.mp a
    have z (k : Nat) : f (d+k)≤n := by
      have h : f (d+k)≠n+1 := fun e => u ⟨_,by omega,e⟩
      have := b (d+k);omega
    obtain ⟨k,g⟩ := ih (fun i => f (d+i)) z
    refine ⟨k,?_⟩
    intro l
    obtain ⟨i,h,e⟩ := g l
    exact ⟨d+i,by omega,e⟩

/-- Neither the slot nor the absolute phases depend on the tap in this
unbounded subfamily. All taps use one and the same unmodified row. -/
theorem shared : ∃ t s, ∀ d : Nat, ∃ i,
    d≤i ∧ threshold 5≤i ∧ atSite i< -(d:Int) ∧ startTime i=t ∧
    Station (frame start t) (atSite i) (2^i) s := by
  let g (i : Nat) := action (sample i) (atSite i) (2^i)
  let f (i : Nat) := 64*startTime i+(g i).index
  obtain ⟨k,b⟩ := frequent f (64*5266) (fun i => by
    have := (g i).code.1
    unfold f startTime offset;omega)
  obtain ⟨r,_,u⟩ := b 0
  obtain ⟨s,c⟩ := hasClock (g r)
  refine ⟨startTime r,s,?_⟩
  intro d
  obtain ⟨i,h,e⟩ := b (d+threshold 5)
  have eq := e.trans u.symm
  have v := (g i).code
  have w := (g r).code
  unfold f at eq
  have same : startTime i=startTime r := by omega
  have key : g i=g r := by rw [← v.2,← w.2,show (g i).index=(g r).index by omega]
  have z := depth i
  refine ⟨i,by omega,by omega,by unfold atSite site;omega,same,?_⟩
  rw [← same]
  apply at_depth (by omega)
  change Fits (g i) s
  rw [key];exact c

end Rule30.Rotor.Retain
