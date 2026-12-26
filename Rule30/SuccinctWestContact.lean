import Rule30.SuccinctWestPort

/-! At the contact itself fourteen matching cells suffice for a
live command on an exact moving background. Thirteen do not. -/
namespace Rule30.Succinct.West.Wave
open Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight
open Command Barrier
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 14000000
attribute [local irreducible] Rule30.run

def reach (v : Nat) : Nat :=
  if v=369 ∨ v=426 then 14 else if v=342 ∨ v=427 then 2 else 1

theorem cutoff (v : Nat) : 0<reach v ∧ reach v≤14 := by
  unfold reach
  split <;> first | decide | split <;> decide

theorem certified : ∀n : Fin 205,∀m : Fin 5,∀u : Bool,
    word (member n.val) (-9) 9=token ⟨m,u⟩ →
    if token ⟨m,u⟩=345 then
      m=2 ∧ u=true ∧ test (strip (member n.val) 0) ∧ word (member n.val) 0 2=1
    else test (strip (member n.val) (↑(reach (token ⟨m,u⟩)))) := by
  unfold test
  decide +kernel

theorem contact {x y : Row} {c : Op} (d : Drifts x) (k : carries x c)
    (u : ∀i<14,y i=x i) (t : Nat) : run y (8*t) (-↑t)=run x (8*t) (-↑t) := by
  have p := (safe d k).1
  obtain ⟨n,rfl⟩ := classify_row d
  cases c with
  | mk m b =>
    have h := certified n m b k
    split at h
    · obtain ⟨rfl,rfl,v,e⟩ := h
      have r : word y 0 2=1 := by
        rw [←e]
        apply Nat.eq_of_testBit_eq
        intro i
        simp only [word,Plan.Packed.pack_bit]
        by_cases a : i<2
        · rw [u _ (by omega)]
        simp [a]
      have a := tiles (x:=member n.val) (y:=member n.val) (o:=0) p fun _ _ => rfl
      rw [Port.holds v a k (tiles p fun i l => u i (by omega)) (Port.start r),
          Port.holds v a k a (Port.start e)]
    have bound := cutoff (token ⟨m,b⟩)
    simpa using isolation h (tiles p fun i l => u i (by omega))
      (tiles p fun _ _ => rfl) t 0 (-↑t) (by omega)

def receiver := pattern 4 3
def edited : Row := fun i => if i=13 then !receiver i else receiver i

theorem received :
    Drifts receiver ∧ carries receiver ⟨4,false⟩ ∧
    (∀i : Int,i≠13 → edited i=receiver i) ∧ edited 13≠receiver 13 ∧
    run receiver 48 (-6)=false ∧ run edited 48 (-6)=true := by
  refine ⟨actual 4 3,?_,fun i h => if_neg h,?_,?_,?_⟩
  · unfold carries
    decide +kernel
  · simp [edited]
  · rw [sample];decide +kernel
  · rw [sample];decide +kernel

theorem contact_exact (n : Nat) :
    (∀x y : Row,∀c : Op,Drifts x → carries x c → (∀i<↑n,y i=x i) →
      ∀k : Nat,run y (8*k) (-↑k)=run x (8*k) (-↑k)) ↔ 14≤n := by
  constructor
  · intro p
    by_cases h : 14≤n
    · exact h
    obtain ⟨a,b,r,_,e,f⟩ := received
    have g := p receiver edited ⟨4,false⟩ a b (fun i l => r i (by omega)) 6
    change run edited 48 (-6)=run receiver 48 (-6) at g
    rw [f,e] at g
    contradiction
  exact fun h _ _ _ d v e k => contact d v (fun i l => e i (by omega)) k

end Rule30.Succinct.West.Wave
