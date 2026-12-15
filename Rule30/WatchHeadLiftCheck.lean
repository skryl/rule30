import Rule30.WatchHeadLift

/-! A forbidden prefix at tick t cannot coexist with a regular
boundary through t + delay + 1. Allowed windows that escape their list
land in one of these forbidden prefixes. -/
namespace Rule30.HeadLift
open Packet Plan.Packed Ruler
namespace Cert

def Here (x : Row) (j : Int) (s i : Nat) :=
  phase i=s%15 ∧ Has x (j+1) (width i) (cells i)

variable {x : Row} {j : Int} {i s : Nat}

theorem criteria (h : i<1384) :
    (0<width i ∧ width i≤37 ∧ phase i<15 ∧ delay i≤45) ∧
    (if i<1324 then !aligned (phase i) (width i) (cells i) || progress i else
      decide (width i=37 ∧ (cells i).testBit 29=beat (phase i+1) ∧
        ((cells i).testBit 29 || (cells i).testBit 30)=drive (phase i+1)) && progress i)=true := by
  have q := verified ⟨i,h⟩
  rwa [check,Bool.and_eq_true,decide_eq_true_eq] at q

theorem align (b : i<1384) (h : Here x j s i) (a : Rail x j s)
    (f : Rail (frame x 1) j (s+1)) : aligned (phase i) (width i) (cells i)=true := by
  have e := (criteria b).1.1
  have u := h.2 0 e
  simp only [Int.natCast_zero,Int.add_zero] at u
  have x1 := f.1
  change step x (j+1)=_ at x1
  rw [step,Int.add_sub_cancel,localRule,a.1] at x1
  have f0 : beat (phase i)=beat s := by simp [beat,h.1]
  have f1 : beat (phase i+1)=beat (s+1) := by
    unfold beat
    rw [show (phase i+1)%15=(s+1)%15 by have := h.1;omega]
  have d : drive (phase i)=drive s := by simp [drive,h.1]
  rw [aligned,u,f0,f1,d,←a.2,←a.1]
  simp only [beq_self_eq_true,Bool.true_and]
  by_cases n : 1<width i
  · rw [h.2 1 n,a.1]
    simp [x1]
  rw [show width i=1 by omega]
  cases v : x (j+1) <;> simp [v,a.1] at x1 ⊢
  exact x1

theorem next (p : progress i=true) (h : Here x j s i) :
    ∃ n,n<1384 ∧ Here (frame x 1) j (s+1) n ∧ (i<1324 → n<1324 ∧ delay n<delay i) := by
  let f (q : Nat) := x (j+1+↑(width i)+↑q)
  let c := pack f 2
  have u : Has x (j+1+↑(width i)) 2 c := by
    intro k l
    simp [c,f,pack_bit,l]
  have checkC := (of_decide_eq_true p : ∀ q : Fin 4,extendsTo i q.val=true)
    ⟨c,pack_lt f 2⟩
  rw [extendsTo,Bool.and_eq_true,decide_eq_true_eq] at checkC
  rcases checkC with ⟨⟨small,ph,matchW,drop⟩,eq⟩
  refine ⟨_,small,⟨?_,?_⟩,drop⟩
  · rw [ph,h.1]
    omega
  exact (Quad.Glider.after (h.2.append u) 1 (m:=width i) (by omega)).replace matchW eq

theorem impossible {x : Row} {j : Int} {i s : Nat} (b : i<1324) (h : Here x j s i)
    (q : ∀ r≤delay i+1,Rail (frame x r) j (s+r)) : False := by
  have k := (criteria (i:=i) (by omega)).2
  rw [if_pos b,align (by omega) h (by simpa [origin] using q 0 (by omega)) (q 1 (by omega)),
    Bool.not_true,Bool.false_or] at k
  obtain ⟨n,_,e,a⟩ := next k h
  have r := a b
  exact impossible r.1 e (fun u l => by
    rw [←add,Nat.add_assoc]
    exact q _ (by omega))
termination_by delay i
decreasing_by omega

theorem correct (l : 1324≤i) (b : i<1384) (h : Here x j s i) :
    Rail x (j+30) (s+1) ∧ progress i=true := by
  have k := (criteria b).2
  rw [if_neg (by omega),Bool.and_eq_true,decide_eq_true_eq] at k
  refine ⟨?_,k.2⟩
  have e := k.1
  have hd := e.2
  rw [h.2 29 (by omega),h.2 30 (by omega),
    show j+1+↑(29:Nat)=j+30 by omega,show j+1+↑(30:Nat)=j+30+1 by omega] at hd
  unfold Rail beat drive at *
  rw [show (phase i+1)%15=(s+1)%15 by have := h.1;omega] at hd
  exact hd

end Cert
end Rule30.HeadLift
