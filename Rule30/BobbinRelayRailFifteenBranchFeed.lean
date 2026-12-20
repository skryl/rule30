import Rule30.BobbinRelayRailFifteenBranchMix

/-!
Infinite mixed programs of arithmetic, tests and five-state commands. Each requested input
ray is computable from a finite prefix of instructions. Periodic tails
of programs give ultimately periodic spatial exteriors.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Mixed
open RingScan Carry Shadow.Control Counter Counter.Dispatch.Recount
set_option Elab.async false

abbrev Script := Nat → Order

def unroll (f : Script) (j : Nat) : Nat → Tape
  | 0 => dark
  | k+1 => (f j).code.encode (unroll f (j+1) k)

def feed (f : Script) (j : Nat) : Tape := fun i => unroll f j (i+1) i

theorem stable (f : Script) (j k m i : Nat) (l : i<k) (h : k≤m) :
    unroll f j k i=unroll f j m i := by
  induction k generalizing j m i with
  | zero => omega
  | succ k ih =>
    cases m with
    | zero => omega
    | succ m =>
      rw [unroll,unroll]
      have := (f j).cost
      exact Pipe.before (n:=k) (fun r hr => ih _ _ r hr (by omega)) _ _ (by omega)

theorem expose (f : Script) (j : Nat) :
    feed f j=(f j).code.encode (feed f (j+1)) := by
  funext i
  change unroll f j (i+1) i=_
  rw [unroll]
  have := (f j).cost
  exact Pipe.before (n:=i)
    (fun r hr => (stable f (j+1) (r+1) i r (by omega) hr).symm) _ _ (by omega)

theorem equal {f g : Script} {j k : Nat} (h : ∀ i,f (j+i)=g (k+i)) :
    feed f j=feed g k := by
  have e (n : Nat) : unroll f j n=unroll g k n := by
    induction n generalizing j k with
    | zero => rfl
    | succ n ih =>
      rw [unroll,unroll,show f j=g k from h 0,
        ih (j:=j+1) (k:=k+1) (fun i => by rw [Nat.add_assoc,Nat.add_assoc,h])]
  funext i;exact congrFun (e (i+1)) i

def measure (f : Script) (p : Pipe → Nat) (j : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => p (f j).code + measure f p (j+1) n

abbrev width (f : Script) := measure f Pipe.width
abbrev depth (f : Script) := measure f Pipe.depth

theorem last (f : Script) (p : Pipe → Nat) (j k : Nat) :
    measure f p j (k+1)=measure f p j k+p (f (j+k)).code := by
  induction k generalizing j with
  | zero => simp [measure]
  | succ k ih =>
    rw [measure,ih,measure,show j+1+k=j+(k+1) by omega,←Nat.add_assoc]

theorem cost (f : Script) (j k : Nat) :
    118*k≤width f j k ∧ 4*k≤depth f j k := by
  unfold width depth
  induction k with
  | zero => simp [measure]
  | succ k ih =>
    rw [last,last f Pipe.depth]
    have := (f (j+k)).cost
    omega

theorem distance (f : Script) (j k i : Nat) (h : 2*depth f j k≤i) :
    feed f j (width f j k+i)=steps (feed f (j+k)) (depth f j k) i := by
  induction k generalizing j i with
  | zero => simp [width,depth,measure,steps]
  | succ k ih =>
    unfold width depth at *
    rw [measure] at h
    rw [measure,measure,Nat.add_assoc,expose f j,Pipe.after _ _ _ (by omega),
      Nat.add_comm (f j).code.depth,steps_add,show j+(k+1)=j+1+k by omega]
    exact shifted (m:=2*measure f Pipe.depth (j+1) k) (ih (j+1)) _ _ (by omega)

theorem period {f : Script} {j k : Nat} (pos : 0<k) (cycle : ∀ i,f (j+k+i)=f (j+i)) :
    ∃ b p,0<p ∧ b+p≤2^(width f j k+2*depth f j k) ∧ Repeats (feed f j) b p := by
  have e : feed f (j+k)=feed f j := equal cycle
  have := cost f j k
  apply Rec.recurrence (by omega)
  intro i hi
  rw [distance _ _ _ _ hi,e]

theorem ultimate {f : Script} {j k : Nat} (pos : 0<k) (cycle : ∀ i,f (j+k+i)=f (j+i)) :
    Rec.Ultimately (feed f 0) := by
  obtain ⟨b,p,hp,_,r⟩ := period pos cycle
  refine ⟨width f 0 j+2*depth f 0 j+b,p,hp,?_⟩
  intro i hi
  let z := i-width f 0 j
  have l : 2*depth f 0 j+b≤z := by unfold z;omega
  rw [show i=width f 0 j+z by unfold z;omega,Nat.add_assoc,
    distance _ _ _ _ (by omega),distance _ _ _ _ (by omega),Nat.zero_add]
  exact Rec.window _ _ _ _ (by omega) (fun m _ e => r _ (by omega))

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Mixed
