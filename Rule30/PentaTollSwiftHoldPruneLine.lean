import Rule30.PentaTollSwiftHoldPrune

/-! A raw return is needed only at the statically reachable
slots. A single earlier cell supplies the command's operand.
Root loads use literal eastern flags. Every other load uses the
single western lamp numbered j/3−P/3, truncated at zero. -/
namespace Rule30.Penta.Toll.Swift.Hold.Prune
open Nine.Code
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

def board (p : Two.CM.Table) (σ : Two.CM.State) :=
  (input cards Nine.fixed.period Preload.zeros).row (Literal.payload p σ)

def Arrives (x : Row) := ∀j,accept j=true →
  run x (417222*(j/3)-344) 220=run x (Literal.date (j/3)) (Literal.place (j/3))

theorem positive {j : Nat} (a : accept j=true) : 0<j/3 := by
  apply Nat.lt_of_not_ge
  intro h
  have b := allowed a
  have z : Nine.fixed.age 0=Nine.fixed.depth+1 := Nine.Code.unmarked [] _
  rw [openAt,decide_eq_true_eq,show j/9=0 by omega,z] at b
  omega

theorem source {j : Nat} (a : accept j=true) : Literal.select (j/3)=Nine.fixed.fromEast j := by
  apply Bool.eq_iff_iff.mpr
  refine ⟨?_,fun e => (root a e).2⟩
  intro h
  obtain ⟨_,r⟩ := Literal.location h
  have u : Nine.fixed.fromEast (3*(j/3)+2)=true := by rw [r];exact Nine.fixed.rootEast _ _
  rwa [fromEast,show (3*(j/3)+2)/81=j/81 by omega] at u

variable (p : Two.CM.Table) (σ : Two.CM.State)

theorem loaded : Fits (board p σ) cards := periodic.ready _ _

theorem stock (n : Nat) : board p σ (8+↑n)=Literal.board p σ (8+↑n) := by
  rw [board,Literal.board,Hold.stock,eastBit,eastBit]

theorem word {j : Nat} (a : accept j=true) (h : Arrives (board p σ)) :
    let x := board p σ
    receive cards x j=(Nine.fixed.seedBit (encode p σ) j || hold Nine.fixed.period (voice x) j) := by
  let x := board p σ
  have e : Fits x cards := loaded p σ
  have b (k : Nat) (v : voice x k=true) : Nine.fixed.openAt (k/3)=true := allowed (heard e k v)
  change (accept j && wire x j)=(Nine.fixed.seedBit (encode p σ) j ||
    hold Nine.fixed.period (voice x) j)
  rw [a,Bool.true_and,current,sample,if_neg (Nat.ne_of_gt (positive a)),h _ a,
    ←Nine.Code.single _ b _,mux,Literal.date,Literal.place]
  cases f : Literal.select (j/3) with
  | true =>
    rw [←source a,f,if_pos rfl,if_pos rfl,if_pos rfl]
    change board p σ (8+↑(Literal.point (j/3)))=_
    rw [stock,←Nine.fixed.startAt _ _ (allowed a)]
    exact Literal.content p σ _ f
  | false =>
    rw [←source a,f,if_neg (by decide),if_neg (by decide),if_neg (by decide)]
    change voice x (j/3-Nine.fixed.period/3)=_
    rw [←Nine.fixed.laterAt,laterBit]
    split
    · rw [Nat.sub_eq_zero_of_le (by omega),early e]
    rfl

theorem line (h : Arrives (board p σ)) :
    let x := board p σ
    Nine.fixed.Line (encode p σ) (receive cards x) (voice x) := by
  let x := board p σ
  have e : Fits x cards := loaded p σ
  constructor
  intro j
  constructor
  · intro b
    have a : accept j=true := ((Bool.and_eq_true _ _).mp b).1
    rw [word p σ a h,Bool.or_eq_true,Nine.fixed.seedBit_iff,hold_iff] at b
    obtain s|⟨k,r,l,v,rfl⟩ := b
    · exact .inl s
    have t := (openCopy (allowed (heard e k v)) r l).mp (allowed a)
    exact .inr ⟨k,v,by rw [route,Nat.mul_one,t]⟩
  intro b
  have a : accept j=true := by
    obtain s|⟨k,v,rfl⟩ := b
    · exact first (Literal.initial p σ) s
    exact after e k v
  rw [word p σ a h,Bool.or_eq_true,Nine.fixed.seedBit_iff,hold_iff]
  obtain s|⟨k,v,rfl⟩ := b
  · exact .inl s
  exact .inr ⟨k,_,Nine.fixed.tritBound (k/3),v,by rw [route,Nat.mul_one]⟩

theorem reduction (h : Arrives (board p σ)) :
    let x := board p σ
    (∀j,run x (length*j) 4=sample x (j/3)) ∧
    (∀t,sparse (run x) t ↔ plate.fires (run x t)) ∧
    (plate.eventually x ↔ Two.CM.Terminates p σ) ∧
    ((∀n,∃t,n≤t ∧ sparse (run x) t) ↔ Two.CM.Terminates p σ) := by
  let u := unit (Triad.instanceFor p σ)
  have e := loaded p σ
  have o : (flow u (board p σ)).Ordered := fun k => ⟨_,(line p σ h).fifo (active e) k⟩
  exact ⟨fun j => (e.data j).trans (current _ _),fun t => (e.every t).1,
    (alarm u e o).trans (Triad.universal p σ),(repeated u e o).trans (Triad.universal p σ)⟩

end Rule30.Penta.Toll.Swift.Hold.Prune
