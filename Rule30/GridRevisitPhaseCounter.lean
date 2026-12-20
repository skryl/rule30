import Rule30.HiddenFollowPhase

/-!
A six-cell counter directly on the period-34 command field.
A whole idle period increments its two payload bits. Seven ticks
after a beat the terminal pulse inverts the AND of both bits while
the unbroken clock writes the AND. No phase converter is needed.
-/
namespace Rule30.Grid.Revisit.PhaseCounter
open HiddenTile
open HiddenFollow.Phase
open Ruler (frame)

abbrev Value := Fin 4
def value (n : Nat) : Value := ⟨n%4,by omega⟩
def hi (v : Value) := v.val.testBit 1
def lo (v : Value) := v.val.testBit 0
def bits (v : Value) := 2*(hi v).toNat+4*(lo v).toNat
def spin (v : Value) : Nat → Nat
  | 0 => bits v
  | t+1 => tick (2^6*pair (18+t)+spin v t)%2^6

def In (x : Row) (j : Int) (v : Value) := Strip x (j-6) 6 (bits v)

def Out (x : Row) (j : Int) (v : Value) (arrived : Bool) :=
  x (j-6)=(arrived ^^ (hi v && lo v)) ∧
  x (j-5)=(arrived ^^ hi v) ∧ x (j-4)=lo v

variable {x : Row} {j : Int} {v : Value} {t p n s k a : Nat}

theorem read (h : In x j v) :
    x (j-6)=false ∧ x (j-5)=hi v ∧ x (j-4)=lo v ∧
    x (j-3)=false ∧ x (j-2)=false ∧ x (j-1)=false := by
  have e (i : Nat) (u : i<6) : x (j-↑(6-i:Nat))=(bits v).testBit i := by
    rw [show j-↑(6-i:Nat)=j-6+↑i by omega];exact h i u
  have g := (by decide : ∀v : Value,(bits v).testBit 0=false ∧ (bits v).testBit 1=hi v ∧
      (bits v).testBit 2=lo v ∧ (bits v).testBit 3=false ∧
      (bits v).testBit 4=false ∧ (bits v).testBit 5=false) v
  exact ⟨(e 0 (by decide)).trans g.1,(e 1 (by decide)).trans g.2.1,
    (e 2 (by decide)).trans g.2.2.1,(e 3 (by decide)).trans g.2.2.2.1,
    (e 4 (by decide)).trans g.2.2.2.2.1,(e 5 (by decide)).trans g.2.2.2.2.2⟩

theorem bounded (v : Value) (t : Nat) : spin v t<2^6 := by
  cases t with
  | zero => exact (by decide : ∀v : Value,bits v<2^6) v
  | succ t => rw [spin];exact Nat.mod_lt _ (by decide)

theorem cycle (v : Value) : spin v 34=bits (value (v.val+1)) := by decide +revert +kernel

theorem next (v : Value) (t : Nat) : spin v (34+t)=spin (value (v.val+1)) t := by
  induction t with
  | zero => exact cycle v
  | succ t ih =>
    rw [←Nat.add_assoc,spin,ih]
    symm
    rw [spin,pair,pair,show (18+(34+t))%34=(18+t)%34 by omega]

theorem beats (a n : Nat) : spin (value a) (34*n)=bits (value (a+n)) := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    have u : value ((value a).val+1)=value (a+1) := by
      apply Fin.ext;change (a%4+1)%4=(a+1)%4;omega
    rw [Nat.mul_succ,Nat.add_comm,next,u,ih,show a+1+n=a+(n+1) by omega]

private theorem effect : ∀q : Fin 4, ∀y : Fin 64,
    tick (2^6*q.val+y.val)%2^6=tick (2^6*eff q.val+y.val)%2^6 := by decide +kernel

theorem advance (h : Strip x (j-6) 6 (spin v s))
    (g : ∀r,r<t → Border (frame x r) j (18+s+r)) :
    Strip (frame x t) (j-6) 6 (spin v (s+t)) := by
  induction t with
  | zero => rw [Ruler.origin,Nat.add_zero];exact h
  | succ t ih =>
    obtain ⟨q,u,b⟩ := g t (by omega)
    have f := ih (fun r l => g r (by omega))
    have z := Pace.join f (u.trim (m:=2) (by decide) rfl) (bounded v (s+t))
    have e := effect ⟨q%4,by omega⟩ ⟨spin v (s+t),bounded _ _⟩
    dsimp only at e
    rw [show eff (q%4)=eff q by unfold eff;rw [Nat.mod_mod,show q%4%2=q%2 by omega],b] at e
    rw [←Nat.add_assoc,spin,←Nat.add_assoc]
    exact z.next.trim (by decide) e

theorem aligned (h : Strip x (j-6) 6 (spin (value a) s))
    (g : ∀r,r<t → Border (frame x r) j (18+s+r)) (e : s+t=34*n) :
    In (frame x t) j (value (a+n)) := by
  have u := advance h g
  rwa [e,beats] at u

def answer (v : Value) (b : Bool) :=
  (b ^^ (hi v && lo v)).toNat+2*(b ^^ hi v).toNat+4*(lo v).toNat

theorem showOut {b : Bool} (h : Strip x (j-6) 3 (answer v b)) : Out x j v b := by
  have g := (by decide : ∀v : Value, ∀b : Bool,
      (answer v b).testBit 0=(b ^^ (hi v && lo v)) ∧
      (answer v b).testBit 1=(b ^^ hi v) ∧ (answer v b).testBit 2=lo v) v b
  have u := h 0 (by decide)
  have e := h 1 (by decide)
  have z := h 2 (by decide)
  rw [Int.natCast_zero,Int.add_zero] at u
  rw [show j-6+↑(1:Nat)=j-5 by omega] at e
  rw [show j-6+↑(2:Nat)=j-4 by omega] at z
  exact ⟨u.trans g.1,e.trans g.2.1,z.trans g.2.2⟩

theorem idle (h : In x j v) (g : ∀r,r<7 → Border (frame x r) j (18+r)) :
    Out (frame x 7) j v false := by
  have u := advance (s:=0) (v:=v) (j:=j) h g
  exact showOut (u.trim (by decide) ((by decide : ∀v : Value,spin v 7%2^3=answer v false) v))

theorem fire (h : In x j v) (g : State.low.On x j) : Out (frame x 7) j v true := by
  have u : Strip (frame x 0) (j-6) (6+20) (2^6*0xb8c32+bits v) := by
    rw [Ruler.origin]
    exact Pace.join h g (bounded v 0)
  apply showOut
  exact u.next.next.next.next.next.next.next.trim (by decide)
    ((by decide : ∀v : Value,
       tick (tick (tick (tick (tick (tick (tick (2^6*0xb8c32+bits v)))))))%2^3=answer v true) v)

theorem release (h : Strip x (j-6) 6 (spin (value a) s))
    (g : ∀r,r<t → Border (frame x r) j (18+s+r)) (e : s+t=34*n)
    (p : State.low.On (frame x t) j) :
    In (frame x t) j (value (a+n)) ∧ Out (frame x (t+7)) j (value (a+n)) true := by
  have u := aligned h g e
  rw [Ruler.add]
  exact ⟨u,fire u p⟩

theorem pairing (h : Strip x (j-6) 6 (spin (value a) (78*n)))
    (g : ∀r,r<t → Border (frame x r) j (18+78*n+r))
    (e : t+34*k=4342*n) (p : State.low.On (frame x t) j) :
    In (frame x t) j (value (a+130*n-k)) ∧
    Out (frame x (t+7)) j (value (a+130*n-k)) true := by
  rw [show a+130*n-k=a+(130*n-k) by omega]
  exact release h g (by omega) p

end Rule30.Grid.Revisit.PhaseCounter
