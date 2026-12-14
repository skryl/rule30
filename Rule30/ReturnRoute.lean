import Rule30.ReturnMemory

namespace Rule30.ReturnMemory
open Motion

/-- Successive phases on the return path. -/
def phase : Nat → Bool → Bool
  | 0,b => b
  | k+1,b => phase k (!b)

def arriving (y : Tape) : Nat → Tape
  | 0 => y
  | m+1 => carry (arriving y m)

def departing (y : Tape) : Nat → Tape
  | 0 => y
  | k+1 => launch (departing y k)

def destination : Tape := fun i => Latched.col i 0
def route (y : Tape) (k m : Nat) := departing (reverseAt (arriving y m)) k
def beginAt (k m : Nat) : Int := 8+6*(m:Int)-k
def duration (k m : Nat) := 10*k+20+14*m

variable {x : Row} {j : Int} {b : Bool} {y : Tape} {k m a : Nat}

theorem phase_pair (n : Nat) (b : Bool) : phase (2*n+1) (!b)=b := by
  induction n with
  | zero => simp [phase]
  | succ n ih =>
    rw [show 2*(n+1)+1=2*n+1+1+1 by omega,phase,phase,Bool.not_not]
    exact ih

theorem arriving_add (y : Tape) (i m : Nat) :
    arriving y (m+i) = arriving (arriving y m) i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [←Nat.add_assoc,arriving,ih,arriving]

theorem departing_add (y : Tape) (i k : Nat) :
    departing y (k+i)=departing (departing y k) i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [←Nat.add_assoc,departing,ih,departing]

theorem departing_head (e : y 0=true) (k : Nat) : departing y k 0=true := by
  cases k
  · exact e
  rfl

theorem Out.advance (h : Out x j b) (p : Left x j (departing y k)) (high : y 0=true) :
    Left (run x (10*k)) (j+k) y ∧ Out (run x (10*k)) (j+k) b := by
  induction k generalizing x j with
  | zero => simpa [departing,run] using And.intro p h
  | succ k ih =>
    obtain ⟨q,r⟩ := h.right p (departing_head high k)
    rw [show 10*(k+1)=10+10*k by omega,run_add,show j+↑(k+1:Nat)=j+1+k by omega]
    exact ih r q

theorem In.advance (h : In x j b) (p : Left x j (arriving y m)) :
    Left (run x (14*m)) (j-6*(m:Int)) y ∧ In (run x (14*m)) (j-6*(m:Int)) (phase m b) := by
  induction m generalizing x j b with
  | zero => simpa [arriving,phase,run] using And.intro p h
  | succ m ih =>
    obtain ⟨q,r⟩ := h.left p
    rw [show 14*(m+1)=14+14*m by omega,run_add,
      show j-6*↑(m+1:Nat)=j-6-6*(m:Int) by omega,phase]
    exact ih r q

structure Travel (x : Row) (j : Int) (b : Bool) (y : Tape) (k m : Nat) : Prop where
  controller : Left x j (route y k m)
  input : Out x j b

theorem Travel.outbound (h : Travel x j b y k m) (i : Nat) (hi : i≤k) :
    Travel (run x (10*i)) (j+i) b y (k-i) m := by
  have p := h.controller
  rw [route,←Nat.sub_add_cancel hi,departing_add] at p
  have u := h.input.advance p (departing_head (show reverseAt (arriving y m) 0=true by rfl) _)
  exact ⟨u.1,u.2⟩

theorem Travel.sample (h : Travel x j b y k m) (i : Nat) (hi : i<k) :
    run x (10*i+2) (j+i+1)=b := by
  obtain ⟨p,e⟩ := h.outbound i (by omega)
  rw [route,show k-i=k-i-1+1 by omega,departing] at p
  rw [run_add]
  exact e.value p

theorem Travel.returning (h : Travel x j b y k m) :
    Left (run x (10*k+20)) (j+k-8) (arriving y m) ∧
      In (run x (10*k+20)) (j+k-8) (!b) := by
  obtain ⟨p,e⟩ := h.outbound k (Nat.le_refl _)
  rw [route,Nat.sub_self,departing] at p
  rw [run_add]
  exact e.bend p

theorem Travel.inbound (h : Travel x j b y k m) (i : Nat) (hi : i≤m) :
    Left (run x (10*k+20+14*i)) (j+k-8-6*(i:Int)) (arriving y (m-i)) ∧
      In (run x (10*k+20+14*i)) (j+k-8-6*(i:Int)) (phase i (!b)) := by
  obtain ⟨p,e⟩ := h.returning
  rw [←Nat.sub_add_cancel hi,arriving_add] at p
  rw [run_add x (10*k+20)]
  exact e.advance p

theorem Travel.return_bit (h : Travel x j b y k m) (i : Nat) (hi : i≤m) :
    run x (10*k+20+14*i) (j+k-8-6*(i:Int)+1)=phase i (!b) :=
  (h.inbound i hi).2.value

theorem Travel.delivered (h : Travel x (beginAt k m) b destination k m) :
    Latched.Ready (run x (duration k m)) (phase m (!b)) 0 := by
  have p := h.inbound m (Nat.le_refl _)
  rw [show beginAt k m+k-8-6*(m:Int)=0 by unfold beginAt;omega,Nat.sub_self,arriving] at p
  exact p.2.landed p.1

theorem Travel.round_trip {n : Nat} (h : Travel x 0 b destination (12*n+14) (2*n+1)) :
    Latched.Ready (run x (148*n+174)) b 0 := by
  have e : beginAt (12*n+14) (2*n+1)=0 := by unfold beginAt;omega
  have g : Travel x (beginAt (12*n+14) (2*n+1)) b destination (12*n+14) (2*n+1) := by
    rw [e];exact h
  have u := g.delivered
  rw [phase_pair,show duration (12*n+14) (2*n+1)=148*n+174 by unfold duration;omega] at u
  exact u

end Rule30.ReturnMemory
