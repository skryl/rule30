import Rule30.WatchHeadCanalWelcomeSource

/-! Watch one site every tick. The receiver never uses a date.
The sender in these applications still has one preset appointment. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Welcome
open Compass.Pulse (Word)

variable {x : Row} {t : Nat}

theorem Arrival.entry (h : Arrival x t) :
    seen x ∧ (∃r,sample x r) ∧ Solo.Gate.heard x :=
  ⟨⟨_,h.first.1⟩,⟨_,h.firstSample.1⟩,h.accept.signal.2⟩

def attached (x : Row) := quiet x ∨ ∃t,Arrival x t

theorem authentic (a : attached x) :
    (seen x ↔ ∃t,Arrival x t) ∧ (seen x ↔ ∃r,sample x r) ∧ (seen x → Solo.Gate.heard x) := by
  rcases a with h|⟨t,h⟩
  · exact ⟨iff_of_false (silent h) (fun ⟨_,g⟩ => silent h g.entry.1),
      iff_of_false (silent h) (fun ⟨_,u⟩ => never h _ u),fun f => False.elim (silent h f)⟩
  exact ⟨iff_of_true h.entry.1 ⟨_,h⟩,iff_of_true h.entry.1 h.entry.2.1,fun _ => h.entry.2.2⟩

theorem selected (x : Row) (t n : Nat) :
    let y := Solo.Gate.stage t n x
    attached y ∧ (seen y ↔ Solo.Gate.heard y) ∧
    (seen y ↔ run x t (Solo.Gate.port t n)=false) ∧
    (seen y → Arrival y (arrival t n)) ∧ (¬seen y → quiet y) := by
  dsimp only
  rw [Solo.Gate.alarm]
  cases e : run x t (Solo.Gate.port t n)
  · have h := send t n x e
    exact ⟨Or.inr ⟨_,h⟩,iff_of_true h.entry.1 rfl,
      iff_of_true h.entry.1 rfl,fun _ => h,fun f => False.elim (f h.entry.1)⟩
  have h := control t n x e
  exact ⟨Or.inl h,iff_of_false (silent h) (by decide),
    iff_of_false (silent h) (by decide),fun f => False.elim (silent h f),fun _ => h⟩

theorem arbitrary (p : CTS.Program) (w : Word) (k n : Nat) :
    let c := Landing.occupancy p w k n
    let t := Landing.ticks p (Unison.elapsed p w k)
    (seen c.x ↔ Unison.tapeAt p w k=[]) ∧
    (seen c.x → Arrival c.x (arrival t n)) ∧ (¬seen c.x → quiet c.x) := by
  refine ⟨Iff.trans ?_ (Landing.verdict p w k n),?_,?_⟩
  · exact (selected ..).2.1
  · exact (selected ..).2.2.2.1
  exact (selected ..).2.2.2.2

theorem eight (P w : Word) (k n : Nat) :
    seen (Landing.Eight.fixed P w k n).x ↔ Landing.Eight.tape P w k=[] :=
  (arbitrary ..).1

theorem routed (p : CTS.Program) (w : Word) (k i z r : Nat) (b : Bool)
    (e : Solo.Gate.heard (Landing.Pattern.port p w k i z r false).x ↔ b=false) :
    let y := (Landing.Pattern.port p w k i z r false).x
    (seen y ↔ b=false) ∧ (b=true → quiet y) ∧ (b=false → ∃t, Arrival y t) := by
  let y := (Landing.Pattern.port p w k i z r false).x
  have h : seen y ↔ Solo.Gate.heard y := (selected ..).2.1
  have q : ¬seen y → quiet y := (selected ..).2.2.2.2
  have u : seen y → Arrival y
      (arrival (Landing.ticks p (Unison.elapsed p w (k+16*i))) z) := (selected ..).2.2.2.1
  have v := h.trans e
  exact ⟨v, fun a => q (fun f => by have d := v.mp f;rw [a] at d;cases d),
    fun a => ⟨_,u (v.mpr a)⟩⟩

theorem generated (P : Word) (n : Nat) (b : Bool) :
    let c := Landing.Eight.probe P n b
    (seen c.x ↔ b=false) ∧ (b=true → quiet c.x) ∧
      (b=false → ∃t,Arrival c.x t) :=
  routed (Landing.Eight.program P) (Landing.Eight.input [b]) 2 0 n 8 b
    (Landing.Eight.generated P n b).2.1

theorem times (t n : Nat) :
    arrival t n+73+226=Solo.Gate.due t n ∧
    arrival t (n+1)=arrival t n+8905 := by
  have b := (far t n).1
  constructor
  · unfold arrival Solo.Gate.due
    omega
  have h : Solo.Gate.hops t (n+1)=Solo.Gate.hops t n+137 := by
    simp only [Solo.Gate.hops,Nat.mul_succ,Nat.add_assoc]
  unfold arrival
  rw [h]
  omega

theorem shielded (q : quiet x) (e : intact x 73 0) : ¬Solo.Gate.heard x := by
  rintro ⟨s,h⟩
  have g (r : Nat) : run x r 0=Tow.Chime.beat r :=
    keeps e _ (Nat.zero_le r) (fun i _ _ _ => q i) 0 (by decide)
  apply Tow.Chime.noTrip s
  exact ⟨(g _).symm.trans h.1,(g _).symm.trans h.2.1,(g _).symm.trans h.2.2⟩

private def start (a b c d : Bool) :=
  [83,46,7,35,33,1,12,3,45,6,0,2,5,19,4,73][8*a.toNat+4*b.toNat+2*c.toNat+d.toNat]!

set_option maxRecDepth 6400
set_option maxHeartbeats 2500000

theorem four (q : quiet x) (a b c d : Bool) :
    ∃s,line x s=a ∧ line x (s+1)=b ∧ line x (s+2)=c ∧ line x (s+3)=d := by
  refine ⟨start a b c d,?_⟩
  rw [q,q,q,q]
  cases a <;> cases b <;> cases c <;> cases d <;> decide +kernel

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Welcome
