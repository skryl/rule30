import Rule30.LampTwiceWarning

/-!
The exact eight-tick warning needs five simultaneous sites. Four
pairs of inputs force disjoint eastern observations. An additional
phase observation is necessary even with the whole positive half.
-/
namespace Rule30.Quick.LampTwice

set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

def Exact (f : Row → Prop) :=
  ∀ x, Ready x → ∀ t, f (run (row x) t) ↔ alarm.fires (run (row x) (t+8))

theorem exactWarning : Exact warning := fun _ h => reports h

theorem sites : LampRenew.Reads [0,3,4,5,6] warning := by
  intro u v p
  rw [warning,warning,enabled,enabled,armed,armed,p 0 (by decide),p 3 (by decide),
    p 4 (by decide),p 5 (by decide),p 6 (by decide)]

variable {f : Row → Prop} {s : List Int}

private theorem apart (r : LampRenew.Reads s f) {u v : Row} (p : f u) (q : ¬f v) :
    ∃ i∈s, u i≠v i := by
  apply Classical.byContradiction
  intro bad
  exact q ((r u v (fun i l => Classical.byContradiction fun d => bad ⟨i,l,d⟩)).mp p)

theorem western (h : Exact f) (r : LampRenew.Reads s f) : ∃ i∈s, i≤0 := by
  have a : Ready 8 := by decide
  have b : Ready 128 := by decide
  have p : f (run (row 8) 7) :=
    (h 8 a 7).mpr ((a.readout _).mpr (by unfold done;decide +kernel))
  have q : ¬f (run (row 128) 3) := by
    rw [h _ b,b.readout]
    intro d
    exact (by decide : (3+8)%8≠7) d.1
  rw [a.partial 7 (by decide)] at p
  rw [b.partial 3 (by decide)] at q
  obtain ⟨i,l,e⟩ := apart r p q
  refine ⟨i,l,?_⟩
  apply Classical.byContradiction
  intro v
  rw [state,state,if_neg v,if_neg v,
    show sweep 8 7=sweep 128 3 by decide +kernel] at e
  exact e rfl

private abbrev Separate (x y m : Nat) :=
  Ready x ∧ Ready y ∧ mark (Quick.next x)=true ∧ mark (Quick.next y)=false ∧
    sweep x 7 ^^^ sweep y 7=m

private theorem need (h : Exact f) (r : LampRenew.Reads s f) (x y m : Nat)
    (e : Separate x y m) (a b : Int)
    (k : m<2^18 ∧ ∀ i : Fin 18, m.testBit i.val=true → 1+↑i.val=a ∨ 1+↑i.val=b) :
    a∈s ∨ b∈s := by
  obtain ⟨u,v,g,d,p⟩ := e
  have z : f (run (row x) 7) := (h x u 7).mpr ((reports u 7).mp ((pulse u).mpr g))
  have q : ¬f (run (row y) 7) := by
    rw [h _ v,←reports v,pulse v,d];decide
  rw [u.partial 7 (by decide)] at z
  rw [v.partial 7 (by decide)] at q
  obtain ⟨i,l,w⟩ := apart r z q
  by_cases j : i≤0
  · rw [left _ _ j,left _ _ j] at w
    exact (w rfl).elim
  obtain ⟨n,rfl⟩ : ∃ n : Nat, i=1+↑n := ⟨(i-1).toNat,by omega⟩
  rw [right,right] at w
  have t : m.testBit n=true := by
    rw [←p,Nat.testBit_xor]
    cases a : (sweep x 7).testBit n <;> cases b : (sweep y 7).testBit n <;> simp_all
  have hi : n<18 := by
    apply Nat.lt_of_not_ge
    intro f
    have small : m<2^n := Nat.lt_of_lt_of_le k.1 (Nat.pow_le_pow_right (by decide) f)
    exact Bool.noConfusion ((Nat.testBit_lt_two_pow small).symm.trans t)
  rcases k.2 ⟨n,hi⟩ t with o|o
  · left;exact o ▸ l
  right;exact o ▸ l

theorem eastern (h : Exact f) (r : LampRenew.Reads s f) :
    (3∈s ∨ 10∈s) ∧ (4∈s ∨ 11∈s) ∧ (5∈s ∨ 13∈s) ∧ (6∈s ∨ 18∈s) := by
  exact ⟨need h r 1039 1035 516 (by decide +kernel) 3 10 (by decide +kernel),
    need h r 2328 2327 1032 (by decide +kernel) 4 11 (by decide +kernel),
    need h r 551 515 4112 (by decide +kernel) 5 13 (by decide +kernel),
    need h r 8071 6631 131104 (by decide +kernel) 6 18 (by decide +kernel)⟩

theorem minimum (h : Exact f) (r : LampRenew.Reads s f) : 5≤s.length := by
  obtain ⟨i,l,b⟩ := western h r
  obtain ⟨a,c,d,e⟩ := eastern h r
  have sub : ∀ x y z w : Int, x∈s → y∈s → z∈s → w∈s →
      [i,x,y,z,w].Nodup → 5≤s.length := by
    intro x y z w p q u v n
    apply LampRenew.size _ _ n
    intro j g
    simp only [List.mem_cons,List.not_mem_nil,or_false] at g
    rcases g with rfl|rfl|rfl|rfl|rfl <;> assumption
  rcases a with a|a <;> rcases c with c|c <;> rcases d with d|d <;> rcases e with e|e <;>
    exact sub _ _ _ _ a c d e (by simp;omega)

end Rule30.Quick.LampTwice
