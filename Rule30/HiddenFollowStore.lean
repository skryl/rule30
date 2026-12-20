import Rule30.HiddenFollowCausal

/-!
The four hidden labels are independent. In an idle installation
the record repeats forever in the moving frame. In action, either
data label can still be changed by a single-cell edit strictly
after the AND address has been generated.
-/
namespace Rule30.HiddenFollow.Computed
open HiddenTile HiddenTile.Relay
open Ruler (frame)
open Register (detector)

theorem suffix (n : Nat) (q x y b c : Bool) (i : Int) (l : start n+109≤i) :
    source n q x y b c i=lane false 15 (i-(start n+109)) := by
  by_cases g : start n+239≤i
  · exact upper _ _ _ g
  have p : ∀ q x y b c, pack q x y b c >>> 109 = pack false false false false false >>> 109 := by
    decide +kernel
  have z : ∀ j : Fin 130, (pack false false false false false).testBit (109+j.val)=
      lane false 15 j.val := by decide +kernel
  have k := z ⟨(i-(start n+109)).toNat,by omega⟩
  dsimp only at k
  rw [← Nat.testBit_shiftRight] at k
  rw [show i=start n+↑(109+(i-(start n+109)).toNat:Nat) by omega,
      (ready n q x y b c).1 _ (by omega),←Nat.testBit_shiftRight,p,k]
  congr 1
  omega

theorem tail (n : Nat) (q x y b c : Bool) (t : Nat) (i : Int) (l : start n+109≤i) :
    frame (source n q x y b c) t i=lane false (15+t) (i-(start n+109)) := by
  induction t generalizing i with
  | zero => rw [Ruler.origin,suffix _ _ _ _ _ _ _ l]
  | succ t ih =>
    rw [advance,ih _ (by omega),ih _ (by omega),ih _ (by omega),Nat.add_succ,lane_next,
      show i+1-(start n+109)=i-(start n+109)+1 by omega,
      show i+2-(start n+109)=i-(start n+109)+2 by omega]

theorem idle (n : Nat) (x y b c : Bool) (i : Int) (l : start n≤i) :
    frame (source n false x y b c) 17 i=source n false x y b c i := by
  by_cases e : start n+109≤i
  · rw [tail _ _ _ _ _ _ _ _ e,suffix _ _ _ _ _ _ _ e]
    rfl
  have z : ∀ x y b c, play (pack false x y b c) 17 % 2^109 =
      pack false x y b c % 2^109 := by decide +kernel
  have h := (ready n false x y b c).1
  rw [show i=start n+↑(i-start n).toNat by omega,
    ((evolve h 17).trim (m:=109) (by decide) (z x y b c)) _ (by omega),
    (Strip.trim h (m:=109) (by decide) rfl) _ (by omega)]

theorem retained (n : Nat) (x y b c : Bool) (k : Nat) (i : Int) (l : start n≤i) :
    frame (source n false x y b c) (17*k) i=source n false x y b c i := by
  induction k with
  | zero => rw [Nat.mul_zero,Ruler.origin]
  | succ k ih =>
    rw [Nat.mul_succ,Nat.add_comm,Ruler.add,Ruler.same (idle n x y b c) _ _ l,ih]

variable {n t r : Nat} {q x y b c Q X Y B C : Bool}

theorem unchanged (n : Nat) (h : t≤91) (i : Int) (l : i<start n) :
    frame (source n q x y b c) t i=frame (source n Q X Y B C) t i := by
  induction t generalizing i with
  | zero =>
    rw [Ruler.origin,Ruler.origin,(ready ..).2 _ l,(ready ..).2 _ l]
  | succ t ih =>
    have p (j : Int) (v : j<start n+2) :
        frame (source n q x y b c) t j=frame (source n Q X Y B C) t j := by
      by_cases a : j<start n
      · exact ih (by omega) _ a
      rw [show j=start n+↑(j-start n).toNat by omega,
        (ready n q x y b c).1.pair t (by omega) _ (by omega),
        (ready n Q X Y B C).1.pair t (by omega) _ (by omega)]
    rw [advance,advance,p _ (by omega),p _ (by omega),p _ (by omega)]

theorem oneChange (n : Nat) (h : t≤54) (l : r≤108)
    (u : play (pack q x y b c) t ^^^ play (pack Q X Y B C) t = 2^r) :
    flip (run (source n q x y b c) t) (start n+↑(r+t)) = run (source n Q X Y B C) t := by
  have p := ready n q x y b c
  have w := ready n Q X Y B C
  have tog (i : Int) :
      (frame (source n q x y b c) t i ^^ frame (source n Q X Y B C) t i)=decide (i=start n+↑r) := by
    by_cases v : i<start n
    · rw [unchanged (Q:=Q) (X:=X) (Y:=Y) (B:=B) (C:=C) n (by omega) _ v,
        decide_eq_false (by omega),Bool.xor_self]
    by_cases z : start n+109≤i
    · rw [tail _ _ _ _ _ _ _ _ z,tail _ _ _ _ _ _ _ _ z,
        decide_eq_false (by omega),Bool.xor_self]
    rw [show i=start n+↑(i-start n).toNat by omega,(evolve p.1 t) _ (by omega),
      (evolve w.1 t) _ (by omega),← Nat.testBit_xor,u,Nat.testBit_two_pow]
    by_cases g : r=(i-start n).toNat
    · rw [decide_eq_true g,decide_eq_true (by omega)]
    rw [decide_eq_false g,decide_eq_false (by omega)]
  funext j
  have g := tog (j-↑t)
  rw [frame,frame,Int.sub_add_cancel] at g
  rw [flip,put]
  split
  · subst j
    rw [decide_eq_true (by omega)] at g
    exact (show ∀ a b : Bool, (a ^^ b)=true → (!a)=b by decide) _ _ g
  rw [decide_eq_false (by omega)] at g
  exact (show ∀ a b : Bool, (a ^^ b)=false → a=b by decide) _ _ g

theorem masks : ∀ q x y b c,
    (play (pack q x y b c) 0 ^^^ play (pack (!q) x y b c) 0 = 2^107) ∧
    (play (pack q x y b c) 0 ^^^ play (pack q x (!y) b c) 0 = 2^92) ∧
    (play (pack q x y b c) 41 ^^^ play (pack q x y b (!c)) 41=2^46) ∧
    (play (pack q x y b c) 54 ^^^ play (pack q x y (!b) c) 54=2^30) := by decide +kernel

theorem toggles (n : Nat) (q x y b c : Bool) :
    let z := source n q x y b c
    let j := start n
    flip z (j+107)=source n (!q) x y b c ∧
    flip z (j+92)=source n q x (!y) b c ∧
    flip (run z 41) (j+87)=run (source n q x y b (!c)) 41 ∧
    flip (run z 54) (j+84)=run (source n q x y (!b) c) 54 := by
  obtain ⟨p,v,g,w⟩ := masks q x y b c
  exact ⟨oneChange (r:=107) n (by decide) (by decide) p,
    oneChange (r:=92) n (by decide) (by decide) v,
    oneChange (r:=46) n (by decide) (by decide) g,
    oneChange (r:=30) n (by decide) (by decide) w⟩

theorem later (m : 180≤n) (x y b c : Bool) (s : Nat) (h : s≤91) :
    detector.eventually (run (source n true x y b c) s) ↔ select (x && y) b c=true := by
  constructor
  · rintro ⟨k,u⟩
    rw [←run_add,verdict m] at u
    exact u.2.2
  intro u
  refine ⟨68*n+171-s,?_⟩
  rw [←run_add,verdict m]
  exact ⟨by omega,rfl,u⟩

theorem entries (m : 180≤n) (x y b c : Bool) :
    let z := source n true x y b c
    let j := start n
    (pivotal (run z 41) (j+87) ↔ run z 39 (j+105)=true) ∧
    (pivotal (run z 54) (j+84) ↔ run z 39 (j+105)=false) := by
  dsimp only [pivotal]
  obtain ⟨_,_,u,v⟩ := toggles n true x y b c
  rw [u,v,(ready ..).1.history.2.2.2.1]
  simp only [later m _ _ _ _ 41 (by decide),later m _ _ _ _ 54 (by decide)]
  cases x <;> cases y <;> cases b <;> cases c <;> decide

end Rule30.HiddenFollow.Computed
