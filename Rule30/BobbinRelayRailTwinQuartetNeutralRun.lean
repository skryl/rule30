import Rule30.BobbinRelayRailTwinQuartetNeutral

/-!
Forward execution through the synchronization strip. Each pair
of swap commands is an identity on every label and count, with
an arbitrary prepared continuation at its western edge.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Quartet.Neutral
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxHeartbeats 3600000
set_option maxRecDepth 4700

def program (k : Nat) := List.replicate k Op.swap
def raw (r : Nat) := Stage.periodic 60 (Op.swap.card.raw r)

theorem layer (k : Nat) (r : Nat) (s : Tape) :
    Closure.prepare r (load (program k) s) =
    Rec.concat (raw r) (60*k) (Closure.prepare (r+45*k) s) := by
  induction k generalizing r with
  | zero =>
    funext j
    rw [Nat.mul_zero,Nat.add_zero,Rec.concat,if_neg (by omega),Nat.sub_zero]
    rfl
  | succ k ih =>
    have a : program (k+1)=Op.swap::program k := List.replicate_succ
    have u := Closure.raw Op.swap.card (load (program k) s) r
    change Closure.prepare r (load (Op.swap::program k) s)=
      Rec.concat (Op.swap.card.raw r) 60 (Closure.prepare (r+45) (load (program k) s)) at u
    rw [a,u,ih,show raw (r+45)=raw r by
      rw [raw,raw,Card.raw,Card.raw,show (r+45)%15=r%15 by omega],
      show r+45+45*k=r+45*(k+1) by omega]
    funext j
    simp only [Rec.concat]
    by_cases h : j<60
    · rw [if_pos h,if_pos (by omega),raw,Stage.periodic,Nat.mod_eq_of_lt h]
    rw [if_neg h]
    by_cases g : j<60*(k+1)
    · rw [if_pos (by omega),if_pos g,raw,Stage.periodic,Stage.periodic,
        show (j-60)%60=j%60 by omega]
    rw [if_neg (by omega),if_neg g,show j-60-60*k=j-60*(k+1) by omega]

theorem layout (k : Nat) (s : Tape) :
    load (program k) s=Rec.concat strip (60*k) (Closure.prepare (45*k) s) := by
  have h := layer k 0 s
  rw [Nat.zero_add] at h
  exact h

theorem costs (k : Nat) : ticks (program k)=45*k ∧ span (program k)=60*k := by
  induction k with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih =>
    have a : program (k+1)=Op.swap::program k := List.replicate_succ
    rw [a,ticks,span,ih.1,ih.2,show Op.swap.time=45 by rfl,show Op.swap.span=60 by rfl]
    omega

theorem neutral (k : Nat) (j : Label) :
    label (program (2*k)) j=j ∧ raise (program (2*k)) j=0 := by
  induction k with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih =>
    have a : program (2*(k+1))=program (2*k)++[.swap,.swap] := by
      rw [Nat.mul_succ,program,program,←List.replicate_append_replicate]
      rfl
    have e := label_append (program (2*k)) [.swap,.swap] j
    rw [a,e.1,e.2,ih.1,ih.2]
    cases j <;> exact ⟨rfl,rfl⟩

variable {x s : Tape} {i n t : Nat} {j : Label}

theorem through (h : AtLabel x n i j)
    (d : drop x n=Rec.concat strip (60*blocks t) (Closure.prepare (45*blocks t) s)) :
    AtLabel (steps x (45*blocks t)) (cut n t) i j ∧
    drop (steps x (45*blocks t)) (cut n t)=s := by
  rw [←layout] at d
  have q := execute (program (blocks t)) h d
  have e : label (program (blocks t)) j=j ∧ raise (program (blocks t)) j=0 :=
    neutral (t/30+2) j
  rw [e.1,e.2,(costs _).1,(costs _).2,Nat.add_zero] at q
  exact q

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Quartet.Neutral
