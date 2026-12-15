import Rule30.Quad.GliderGuardSeed

/-! One fixed periodic observation path. The detector accepts on a
single high sample. No balance or instruction is supplied to it. -/
namespace Rule30.Quad.Glider.Guard
open Ruler (frame add)
open Packet Choice

def tick (n : Nat) := 2148+14222*n
def point (n : Nat) : Int := -634-4310*↑n
def pulse (x : Row) (n : Nat) := run x (tick n) (point n)
def alarm (x : Row) := ∃ n,pulse x n=true

def request (w : Program) (n : Nat) := balance w n=0 ∧ (opcode w n).check=true

theorem line (n : Nat) :
    tick (n+1)=tick n+14222 ∧ point (n+1)=point n-4310 := by
  unfold tick point
  omega

theorem launch (w : Program) (n : Nat) :
    (stamp (code w) false (2*n) : Int) = 14222*↑n+46*balance w n := by
  unfold stamp balance
  omega

theorem probe (w : Program) (n : Nat) (e : 0≤balance w n) :
    Probe (frame (seed w) (2114+14222*n)) (bus 0 (2*n))
      (opcode w n).check (balance w n==0) := by
  have g := (start w).visit (2*n) n (by unfold balance at e;omega)
  rw [first,show clock (2*n)+46*n=2114+14222*n by unfold clock;omega,
    show (n==count (code w) false (2*n))=(balance w n==0) by
      rw [Bool.eq_iff_iff,beq_iff_eq,beq_iff_eq];unfold balance;omega] at g
  exact g

theorem receiver (w : Program) (n : Nat) (e : 0≤balance w n) :
    run (seed w) (tick n-34) (point n-34)=false ∧
    pulse (seed w) n=((opcode w n).check && (balance w n==0)) ∧
    run (seed w) (tick n+7) (point n+7)=false := by
  have g := probe w n e
  have u := g.change.2
  have v := g.after.2
  rw [←add] at u v
  have pos : point n=bus 0 (2*n)-29+↑(2114+14222*n+34) := by unfold point bus site;omega
  rw [pulse,pos,show tick n=2114+14222*n+34 by unfold tick;omega,
    show 2114+14222*n+34-34=2114+14222*n by omega,
    show 2114+14222*n+34+7=2114+14222*n+41 by omega,
    show bus 0 (2*n)-29+↑(2114+14222*n+34)-34=bus 0 (2*n)-29+↑(2114+14222*n) by omega,
    show bus 0 (2*n)-29+↑(2114+14222*n+34)+7=bus 0 (2*n)-29+↑(2114+14222*n+41) by omega]
  exact ⟨g.before.2,u,v⟩

theorem sample_iff (w : Program) (n : Nat) (e : 0≤balance w n) :
    pulse (seed w) n=true ↔ request w n := by
  rw [(receiver w n e).2.1,Bool.and_eq_true,beq_iff_eq,request,and_comm]

theorem response (w : Program) (n : Nat) (e : request w n) :
    run (seed w) (tick n+1) (point n)=true := by
  have g := (probe w n (by rw [e.1];omega)).reply
  rw [←add,address_eq,e.2,if_pos rfl,e.1,show ((0:Int)==0)=true by decide] at g
  rw [show tick n+1=2114+14222*n+35 by unfold tick;omega,
    show point n=bus 0 (2*n)-29-1+↑(2114+14222*n+35) by unfold point bus site;omega]
  exact g

theorem survive (w : Program) (n : Nat) (e : 0≤balance w n) (a : ¬request w n) :
    0≤balance w (n+1) := by
  rw [advance]
  unfold request at a
  cases c : opcode w n <;> simp [c,Op.check,Op.delta] at a ⊢ <;> omega

theorem safe (w : Program) (n : Nat) (a : ∀ k<n,¬request w k) :
    0≤balance w n := by
  induction n with
  | zero => rw [initial];omega
  | succ n ih => exact survive w n (ih (fun k h => a _ (by omega))) (a _ (by omega))

def Faithful (w : Program) (read : Nat → Bool) :=
  ∀ n,0≤balance w n → (read n=true ↔ request w n)

theorem Faithful.clear {w : Program} {read : Nat → Bool} (f : Faithful w read) (n : Nat) :
    (∀ k<n,read k=false) ↔ ∀ k<n,¬request w k := by
  induction n with
  | zero => simp
  | succ n ih =>
    constructor
    · intro h
      have a := ih.mp (fun k u => h k (by omega))
      intro k u
      by_cases small : k<n
      · exact a k small
      rw [show k=n by omega,←f n (safe w n a),h _ (by omega)]
      decide
    intro h k u
    have a : 0≤balance w k := safe _ _ (fun j e => h j (by omega))
    have g := mt (f k a).mp (h k u)
    exact Bool.eq_false_iff.mpr g

theorem clear (w : Program) (n : Nat) :
    (∀ k<n,pulse (seed w) k=false) ↔ ∀ k<n,¬request w k :=
  Faithful.clear (sample_iff w) n

theorem first_hit (w : Program) (n : Nat) :
    ((∀ k<n,pulse (seed w) k=false) ∧ pulse (seed w) n=true) ↔
    ((∀ k<n,¬request w k) ∧ request w n) := by
  rw [clear]
  exact ⟨fun h => ⟨h.1,(sample_iff _ _ (safe _ _ h.1)).mp h.2⟩,
    fun h => ⟨h.1,(sample_iff _ _ (safe _ _ h.1)).mpr h.2⟩⟩

theorem Faithful.detects {w : Program} {read : Nat → Bool} (f : Faithful w read) :
    (∃ n,read n=true) ↔ ∃ n,request w n := by
  constructor
  · rintro ⟨n,h⟩
    apply Classical.byContradiction
    intro g
    have a := (f.clear (n+1)).mpr (fun k _ v => g ⟨k,v⟩)
    rw [a _ (by omega)] at h
    contradiction
  rintro ⟨n,h⟩
  apply Classical.byContradiction
  intro g
  have a := (f.clear (n+1)).mp (fun k _ => Bool.eq_false_iff.mpr (fun v => g ⟨k,v⟩))
  exact a n (by omega) h

theorem detects (w : Program) : alarm (seed w) ↔ ∃ n,request w n :=
  Faithful.detects (sample_iff w)

theorem finite (w : Program) (n : Nat) (e : request w n) : n<w.length := by
  by_cases a : n<w.length
  · exact a
  have g := e.2
  rw [outside w _ (by omega)] at g
  contradiction

end Rule30.Quad.Glider.Guard
