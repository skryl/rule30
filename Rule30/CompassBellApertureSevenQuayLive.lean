import Rule30.CompassBellApertureSevenQuayOutput

/-!
A source frame contains every nonnegative-indexed bit of the
eastern word. The clock reads site 0, and the measured bit is
at site 3. One scanner epoch advances one physical tick.
-/
namespace Rule30.Watched.Control.Seven.Edge.Quay
variable {driver : Driver}
open Well (scanner Config Journey)

def Prepared (σ : Processor driver) (c : Track driver) (t x : Nat) (a : Config σ) :=
  ∃ k r n p,t≤k ∧ 6≤n ∧ r+c.width+1+n≤2^k ∧ Well.Blank n x ∧
    a=(scanner σ).state 0 (Well.board k (r+c.width+1+n) (phase t) (line c r p t x))

def Placed (s : Row) (x : Nat) := ∀ i : Nat,s (1+↑i)=x.testBit i

def Linked (σ : Processor driver) (c : Track driver) (t : Nat) (s : Row) (a : Config σ) :=
  ∃ x, Placed s x ∧ Prepared σ c t x a

variable {σ : Processor driver} {c : Track driver} {s : Row} {a : Config σ} {x t : Nat}

theorem Prepared.leg (h : Prepared σ c t x a) (e : Bool) :
    let y := tick (c.pulse t) x
    ∃ b, Leg σ (if t%15=12 then some (y.testBit 2,e) else none) a b ∧
      Prepared σ c (t+1) (edit (phase t) e y) b := by
  obtain ⟨k,r,n,p,d,u,v,w,rfl⟩ := h
  have y := epochLeg c r p t σ w u v e
  simp only [report,show 2<n+1 by omega,true_and,Well.probe,phase,decide_eq_true_eq,
    show 15+t%15=27 ↔ t%15=12 by omega] at y
  refine ⟨_,y,k+1,r+1,n+1,_,by omega,by omega,by rw [Nat.pow_succ];omega,?_,rfl⟩
  intro i l
  rw [edit,Harbor.toggle]
  split
  · rw [Nat.testBit_xor,Nat.testBit_two_pow,stepBlank w u _ i l]
    simp [show 2≠i by omega,show i≠2 by omega]
  exact stepBlank w u _ _ l

theorem Prepared.advance (h : Prepared σ c t x a) (e : Bool) :
    let y := tick (c.pulse t) x
    ∃ b, Journey σ (if t%15=12 then some (y.testBit 2,e) else none) a b ∧
      Prepared σ c (t+1) (edit (phase t) e y) b := by
  obtain ⟨b,u,v⟩ := h.leg e
  exact ⟨b,u.journey,v⟩

theorem Placed.tick (h : Placed s x) {b : Bool} (q : s 0=b) :
    Placed (step s) (Watched.tick b x) := by
  intro i
  rw [step,h,show (1:Int)+↑i+1=1+↑(i+1:Nat) by omega,h]
  cases i with
  | zero =>
    rw [show (1:Int)+↑(0:Nat)-1=0 by decide,q,tick_zero]
  | succ i => rw [show (1:Int)+↑(i+1:Nat)-1=1+↑i by omega,h,tick_next]

theorem Placed.replace (h : Placed s x) (e : Bool) :
    Placed (Spring.replace e s 3) (Harbor.toggle e x) := by
  cases e
  · exact h
  intro i
  rw [Spring.replace,if_pos rfl,flip,Harbor.toggle,if_pos rfl,
    Nat.testBit_xor,Nat.testBit_two_pow,h]
  by_cases l : i=2
  · subst i
    simp
  rw [if_neg (by omega)]
  simp [l,Ne.symm l]

theorem Linked.leg (h : Linked σ c t s a) (q : s 0=c.pulse t) (e : Bool) :
    ∃ b, Leg σ (if t%15=12 then some (step s 3,e) else none) a b ∧
      Linked σ c (t+1) (Spring.replace (Well.probe (phase t) && e) (step s) 3) b := by
  obtain ⟨x,d,f⟩ := h
  have g := d.tick q
  obtain ⟨b,l,p⟩ := f.leg e
  rw [show step s 3=(tick (c.pulse t) x).testBit 2 from g 2]
  exact ⟨_,l,_,g.replace _,p⟩

theorem Linked.one (h : Linked σ c t s a) (q : s 0=c.pulse t) (e : Bool) :
    ∃ b, Journey σ (if t%15=12 then some (step s 3,e) else none) a b ∧
      Linked σ c (t+1) (Spring.replace (Well.probe (phase t) && e) (step s) 3) b := by
  obtain ⟨b,u,v⟩ := h.leg q e
  exact ⟨b,u.journey,v⟩

theorem Linked.wait {b e : Bool} {d : Config σ} (h : Linked σ c t s a)
    (u : Well.Visit σ b e a d) : 2^t≤u.lead := by
  obtain ⟨x,_,k,r,n,p,f,_,_,_,rfl⟩ := h
  have z := u.trigger
  have a0 := u.before.arrive 0
  rw [Nat.add_zero u.lead,iterateSource] at a0
  rw [←a0,←Well.playNext _ (fun _ => 0)] at z
  exact Nat.le_trans (Nat.pow_le_pow_right (by decide) f)
    (Nat.le_trans (Well.initialLength σ _ _ _ _) (Well.produced (Well.unused _ _ _ _ _) z))

end Rule30.Watched.Control.Seven.Edge.Quay
