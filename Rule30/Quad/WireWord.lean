import Rule30.Quad.ShuttleOrbit

/-!
Efficient checks of literal left-controller prefixes. Rewind and
motion inverse scans are verified by forward packed updates.
-/
namespace Rule30.Quad.WireWord
open Plan.Packed
open Motion (Tape Script)
open Packet (Has agree evolve)
open Preload (restore pre rewind)

/-- Nearest site is the high bit. -/
def Known (v : Tape) (n w : Nat) := ∀ i<n, w.testBit i=v (n-1-i)

variable {v : Tape} {g n a : Nat}

theorem Known.strip (h : Known v n a) {x : Row} {j : Int} (l : Motion.Left x j v) :
    Has x (j+1-↑n) n a := by
  intro i hi
  rw [h i hi,show j+1-↑n+↑i=j-↑(n-1-i) by omega,l]

theorem left (h : Known v n (update 1 (join 1 n a g))) :
    Known (pre g v) n a := by
  let w := join 1 n a g
  have fixed (k : Nat) (hk : k<n+2) :
      w.testBit (n+1-k)=restore g v k := by
    induction k using Nat.strongRecOn with
    | ind k ih =>
    match k with
    | 0 =>
      have u := join_right (L:=1) (x:=a) (y:=g) (i:=n+1) (j:=0)
        (show n≤n+1 by omega)
      simpa [bit,w,restore,show n+1-n=1 by omega] using u
    | 1 =>
      have u := join_right (L:=1) (x:=a) (y:=g) (i:=n) (j:=0) (Nat.le_refl _)
      simpa [bit,w,restore] using u
    | k+2 =>
      let i := n-1-k
      have f : (update 1 w).testBit i=v k := by
        have u := h i (by unfold i;omega)
        rwa [show n-1-i=k by unfold i;omega] at u
      have u := update_bit (L:=1) (i:=i) (j:=0) w
      simp only [bit,Nat.one_mul,Nat.add_zero] at u
      rw [u,show i+1=n+1-(k+1) by unfold i;omega,
        show i+2=n+1-k by unfold i;omega,
        ih (k+1) (by omega) (by omega),ih k (by omega) (by omega)] at f
      rw [restore,←f,show n+1-(k+2)=i by unfold i;omega]
      simp [localRule,Bool.xor_assoc]
  intro i hi
  have u := fixed (n-1-i+2) (by omega)
  rw [show n+1-(n-1-i+2)=i by omega] at u
  have e := join_left (x:=a) (y:=g) (show 0<1 by decide) hi
  simp only [bit,Nat.one_mul,Nat.add_zero] at e
  exact e.symm.trans u

def symbol (q : Bool×Bool) := q.1.toNat+2*q.2.toNat

theorem pairs (v : Tape) (q : Bool×Bool) (i : Nat) :
    Latched.pairs v q i=(restore (symbol q) v (i+1),restore (symbol q) v i) := by
  induction i with
  | zero => rcases q with ⟨a,b⟩;cases a <;> cases b <;> rfl
  | succ i ih => rw [Latched.pairs,ih];rfl

theorem pulse {q : Bool×Bool} {qs : Script} (pos : 1≤n) (e : a.testBit (n-1)=q.1)
    (h : Known (Motion.code v qs) (n-1) (update 1 (join 1 (n-1) a (symbol q)))) :
    Known (Motion.code v (q::qs)) n a := by
  intro i hi
  rw [Motion.code,pairs]
  by_cases top : i=n-1
  · rw [top,Nat.sub_self,e]
    rcases q with ⟨a,b⟩
    cases a <;> cases b <;> rfl
  have u := left h i (by omega)
  rw [pre,show n-1-1-i+2=n-1-i+1 by omega] at u
  exact u

abbrev Parser := Nat → Nat → Bool × Nat

def valid (f : Tape → Tape) (cost guard : Nat) (r : Parser) :=
  ∀ ⦃v : Tape⦄ ⦃n a : Nat⦄, cost+guard≤n → (r n a).1=true →
    Known v (n-cost) (r n a).2 → Known (f v) n a

def bind (cost : Nat) (r s : Parser) : Parser := fun n a =>
  let u := r n a
  let w := s (n-cost) u.2
  (u.1 && w.1,w.2)

theorem valid.bind {f g : Tape → Tape} {u j w k : Nat} {r s : Parser}
    (h : valid f u j r) (l : valid g w k s) (e : j≤w+k) :
    valid (fun v => f (g v)) (u+w) k (WireWord.bind u r s) := by
  intro v n a size z b
  rw [WireWord.bind] at z b
  simp only [Bool.and_eq_true] at z
  apply h (by omega) z.1
  apply l (by omega) z.2
  rwa [Nat.sub_sub]

def play : Script → Parser
  | [], _, a => (true,a)
  | q::qs, n, a =>
    let u := play qs (n-1) (update 1 (join 1 (n-1) a (symbol q)))
    ((a.testBit (n-1)==q.1) && u.1,u.2)

theorem emit (qs : Script) :
    valid (fun v => Motion.code v qs) qs.length 0 (play qs) := by
  induction qs with
  | nil => intro v n a _ _ h;exact h
  | cons q qs ih =>
    intro v n a size ok h
    simp only [List.length_cons] at size h
    simp only [play,Bool.and_eq_true,beq_iff_eq] at ok h
    apply pulse (by omega) ok.1
    apply ih (by omega) ok.2
    rwa [show n-1-qs.length=n-(qs.length+1) by omega]

def look (n a g : Nat) : Nat → Nat
  | 0 => a
  | t+1 => update 1 (join 1 n (look n a g t) (evolve g t))

theorem knownRewind (t : Nat) (h : Known v n (look n a g t)) :
    Known (rewind g t v) n a := by
  induction t generalizing v with
  | zero => exact h
  | succ t ih => rw [rewind]; exact ih (left h)

def front : Parser := fun n a =>
  (agree 28 (a >>> (n-28)) Flight.block,look (n-28) a Flight.block 14)

theorem send : valid Flight.send 28 0 front := by
  intro v n a size ok h
  have t := knownRewind (g:=Flight.block) (a:=a) (n:=n-28) (v:=v) 14 h
  intro i hi
  rw [Flight.send,Adapter.feed,Adapter.write]
  split
  · rename_i e
    let j := i-(n-28)
    have hj : j<28 := by unfold j;omega
    have r := congrArg (fun x : Nat => x.testBit j) (beq_iff_eq.mp ok)
    simp only [Nat.testBit_and,ones_bit,decide_eq_true hj,Bool.and_true,
      Nat.testBit_shiftRight] at r
    rwa [show n-28+j=i by unfold j;omega,show j=28-1-(n-1-i) by unfold j;omega] at r
  have u := t i (by omega)
  rwa [show n-28-1-i=n-1-i-28 by omega] at u

end Rule30.Quad.WireWord
