import Rule30.BobbinRelayRailTwinStageTurnGatedAction

/-!
Physical reads at the two NAND outputs, at the attempted debit and
after a legal subtraction. The count diagnostic watches successive
periods. The debit test always uses the same one cell per command.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 8000000

/-- The counter is a run of high cells and one low. A second ray then
reports the actual marker bit, after the train has passed. -/
def Seen (x : Tape) (t n : Nat) (a : Value) :=
  (∀ k≤a.i, steps x (t+15*k) (n-1)=(k != a.i)) ∧
  steps x (t+15*a.i+5) (n-2)=a.b

variable {x s : Tape} {n j : Nat} {a : Value} {q : Code}

theorem sample (hn : 2≤n) (h : Primed x n pulse (15*(j+a.i)) (lead a.b)) :
    Seen x (15*j) n a := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm 2 m] at h ⊢
  have g : Ahead x (m+1+1) (j+a.i) := by
    have p : past pulse (15*(j+a.i))=train pulse [] (j+a.i) := by
      unfold past part
      rw [show 15*(j+a.i)%15=0 by omega,show 15*(j+a.i)/15=j+a.i by omega]
      rfl
    refine ⟨h.train.trans p,?_⟩
    have r := h.mark
    cases e : a.b <;> rw [e] at r <;> exact (future_cons.mp r).1
  constructor
  · intro k hk
    have e := forward_sample (r:=j+k) g (by omega)
    rw [run_eq,Nat.mul_add] at e
    rw [show m+2-1=m+1 by omega,e]
    by_cases u : k=a.i
    · simp [u]
    exact (bne_iff_ne.mpr (show j+k≠j+a.i by omega)).trans (bne_iff_ne.mpr u).symm
  · have v := h.mark
    rw [show lead a.b=(digits "02210").reverse ++
      (if a.b then warm else cold)::digits "212" by cases a.b <;> rfl] at v
    have r := (future_cons.mp (Live.split v).2).1
    rw [Growth.decode] at r
    change Growth.triple (steps (steps x (15*(j+a.i))) 5 m)
      (steps (steps x (15*(j+a.i))) 5 (m+1))=(if a.b then warm else cold) at r
    rw [←steps_add,Nat.mul_add] at r
    rw [show m+2-2=m by omega]
    have raw (u v b : Bool) (e : Growth.triple u v=(if b then warm else cold)) :
        u=b := by cases b <;> cases u <;> cases v <;> first | rfl | contradiction
    exact raw _ _ _ r

/-- The two NAND outputs and the credit on the unmodified run.
This includes the attempt to subtract from zero. -/
theorem cuts (hn : 2≤n) (h : Primed x n pulse (15*(j+a.i)) (lead a.b))
    (d : drop x n=block q s) :
    Seen x (15*j+180) (n+266) ⟨a.i,a.first q⟩ ∧
    Seen x (15*j+855) (n+1245) ⟨a.i+(a.first q).toNat,a.last q⟩ ∧
    Seen x (15*j+1350) (n+1958) ⟨a.credit q,a.last q⟩ := by
  obtain ⟨r,u,v,_⟩ := pass hn h d
  rw [Nat.add_assoc (j+57)] at u
  rw [show 15*j+180=15*(j+12) by omega,show 15*j+855=15*(j+57) by omega,
    show 15*j+1350=15*(j+90) by omega]
  exact ⟨sample (by omega) r,sample (by omega) u,sample (by omega) v⟩

theorem renewed (hn : 2≤n) (h : Primed x n pulse (15*(j+a.i)) (lead a.b))
    (d : drop x n=block q s) (v : a.enabled q) :
    Seen x (15*j+1365) (n+1958) (a.next q) := by
  rw [show 15*j+1365=15*(j+91) by omega]
  exact sample (by omega) (renew hn h d v).1

theorem debit (hn : 2≤n) (h : Primed x n pulse (15*(j+a.i)) (lead a.b))
    (d : drop x n=block q s) :
    steps x (15*j+1350) (n+1957)=false ↔ ¬a.enabled q := by
  have low := (cuts hn h d).2.2.1 0 (Nat.zero_le _)
  rw [Nat.mul_zero,Nat.add_zero,show n+1958-1=n+1957 by omega] at low
  rw [low,Value.enabled]
  simp only [bne_eq_false_iff_eq]
  omega

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated
