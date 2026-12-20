import Rule30.BobbinRelayRailCountDispatchPhysical

/-!
A compiled guarded comparison. Feed any binary word, spend a chosen
number of units from the resulting register, and dispatch on whether
it is empty. Correctness requires a valid withdrawal. The programs
after dispatch may contain arbitrarily many ordinary instructions.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Counter.Dispatch
open RingScan Shadow.Control
set_option Elab.async false

def spend (s : Tape) := fillTrace (start8 true) (Rec.concat high 4 s)

theorem consume {x s : Tape} {n k : Nat} (h : Ready x n (k+1) (spend s)) :
    Ready (passes x 8) (n+4) k s := by
  have e := restore (start8 true) (firstEight h.profile) (s:=Rec.concat high 4 s) h.tail
  have w : Window (passes x 8) n 4 high := fun i hi => (congrFun e i).trans (if_pos hi)
  exact ⟨recover w (remaining h.profile),by rw [Rec.split,e,Rec.tail]⟩

def withdraw : Nat → Tape → Tape
  | 0,s => s
  | r+1,s => spend (withdraw r s)

theorem paid {x s : Tape} {n k : Nat} (r : Nat) (h : Ready x n k (withdraw r s))
    (l : r≤k) : Ready (passes x (8*r)) (n+4*r) (k-r) s := by
  induction r generalizing x n k with
  | zero => exact h
  | succ r ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [show 8*(r+1)=8+8*r by omega,passes_add,show n+4*(r+1)=n+4+4*r by omega,
        show k+1-(r+1)=k-r by omega]
      exact ih (consume h) (by omega)

def charge (g : Program) (j : Nat) : Nat → Tape → Tape
  | 0,s => s
  | m+1,s => charge g j m (block (g (j+m)) s)

theorem charged {x s : Tape} {n k : Nat} (g : Program) (j m : Nat)
    (h : Ready x n k (charge g j m s)) :
    Ready (passes x (8*m)) (n+60*m) (Stream.update g j k m) s := by
  induction m generalizing s with
  | zero => exact h
  | succ m ih =>
    rw [show 8*(m+1)=8*m+8 by omega,passes_add,show n+60*(m+1)=n+60*m+60 by omega,
      Stream.update]
    exact (choose (ih (s:=block (g (j+m)) s) h)).2

def compile (g : Program) (m r : Nat) (f : Program) :=
  init (charge g 0 m (withdraw r (input (Rail.stock f 0))))
def endpoint (m r : Nat) := 7+60*m+4*r
def scans (m r : Nat) := 8*m+8*r

theorem completed (g : Program) (m r : Nat) (f : Program) (l : r≤Stream.value g m) :
    Ready (passes (compile g m r f) (scans m r)) (endpoint m r) (Stream.value g m-r)
      (input (Rail.stock f 0)) := by
  rw [scans,passes_add]
  exact paid r (charged g 0 m (start _)) l

theorem compare (g : Program) (m r : Nat) (f : Program) (l : r≤Stream.value g m) :
    let sample := fun i => run (row (compile g m r f)) (time (endpoint m r) (scans m r) 0)
      (place (endpoint m r) (scans m r) 0 i)
    let bit := Stream.value g m==r
    sample 9=bit ∧ sample 6=(bit ^^ f 0) ∧ sample 7=(bit || f 0) ∧ sample 11=(bit && f 0) := by
  have e := completed g m r f l
  have bit : (!positive (Stream.value g m-r))=(Stream.value g m==r) := by
    by_cases h : Stream.value g m=r
    · simp [positive,h]
    have a : (Stream.value g m==r)=false := by exact beq_eq_false_iff_ne.mpr h
    have b : (Stream.value g m-r==0)=false := by exact beq_eq_false_iff_ne.mpr (by omega)
    simp [positive,a,b]
  obtain ⟨a,b,c,d,_⟩ := gates f (positive (Stream.value g m-r))
  rw [bit] at a b c d
  exact ⟨(ordinaryAt e 0 9 (by decide)).trans d,(ordinaryAt e 0 6 (by decide)).trans a,
    (ordinaryAt e 0 7 (by decide)).trans b,(ordinaryAt e 0 11 (by decide)).trans c⟩

theorem force (g : Program) (m r : Nat) (f : Program) (l : r≤Stream.value g m) (v : Bool) :
    run (trial (compile g m r f) (endpoint m r) (scans m r) v)
      (time (endpoint m r) (scans m r) 0-launch (endpoint m r) (scans m r))
      (place (endpoint m r) (scans m r) 0 9)=(!v) :=
  (forcedAt (completed g m r f l) v 9 (by decide)).trans (gates f v).2.2.2.1

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Counter.Dispatch
