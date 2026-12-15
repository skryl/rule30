import Rule30.QuickStopFreeTraceWall

/-! A vertical strip at a nonnegative location identifies its
position and time modulo eleven. A high on the left of the
observed pair allows the right-hand reading to be discarded. -/
namespace Rule30.Quick.Stop.Free.Trace

def digit (x : Row) (i : Int) : Nat := if x i then 2 else (x (i+1)).toNat

def Same (x y : Row) (s t : Nat) (i j : Int) (n : Nat) :=
  ∀ r<n,digit (run x (s+r)) i=digit (run y (t+r)) j

variable {x y : Row} {i j : Int} {r s t n : Nat}

theorem digit_lt (x : Row) (i : Int) : digit x i<3 := by
  unfold digit
  cases x i <;> cases x (i+1) <;> decide

private theorem read (h : digit x i=digit y j) :
    x i=y j ∧ (x i || x (i+1))=(y j || y (j+1)) := by
  have q : ∀ a b c d : Bool, (if a then 2 else b.toNat)=(if c then 2 else d.toNat) →
      a=c ∧ (a || b)=(c || d) := by decide +kernel
  exact q _ _ _ _ h

private theorem back (h : digit x i=digit y j) (g : digit (step x) i=digit (step y) j) :
    digit x (i-1)=digit y (j-1) := by
  have v := (read g).1
  rw [step,step,localRule,localRule,(read h).2,Bool.xor_left_inj] at v
  rw [digit,digit,v,show i-1+1=i by omega,show j-1+1=j by omega,(read h).1]

theorem Same.left (h : Same x y s t i j (n+1)) :
    Same x y s t (i-1) (j-1) n := by
  intro r l
  have g := h (r+1) (by omega)
  rw [←Nat.add_assoc,←Nat.add_assoc,run,run] at g
  exact back (h r (by omega)) g

theorem Same.west (d : Nat) (h : Same x y s t i j (n+d)) :
    Same x y s t (i-↑d) (j-↑d) n := by
  induction d generalizing i j with
  | zero => simpa using h
  | succ d ih =>
    rw [←Nat.add_assoc] at h
    rw [show i-↑(d+1:Nat)=i-1-↑d by omega,show j-↑(d+1:Nat)=j-1-↑d by omega]
    exact ih h.left

theorem apart (a : Armed x) (b : Armed y) (s t j : Nat) (l : i<↑j) :
    ¬Same x y s t i ↑j (15+j) := by
  intro h
  have p := h.west j
  obtain ⟨u,m,v⟩ := six b t
  apply omitted a (s+u) (↑j-i-1).toNat
  intro k e
  have z := (read (p (u+k) (by omega))).1
  rw [show i-↑j= -↑((↑j-i-1).toNat+1:Nat) by omega,Int.sub_self,
    ←Nat.add_assoc,←Nat.add_assoc] at z
  exact z.trans (v k e)

private theorem aligned (a : Armed x) (b : Armed y) (h : Same x y s t 0 0 11) :
    s%11=t%11 := by
  have table : ∀ u v : Fin 11, (∀ k : Fin 11,
      (u.val+k.val)%11≠4 → (v.val+k.val)%11≠4 →
      beat (u.val+k.val)=beat (v.val+k.val)) → u.val=v.val := by
    decide +kernel
  refine table ⟨s%11,by omega⟩ ⟨t%11,by omega⟩ ?_
  rintro ⟨k,l⟩ g w
  dsimp only at g w ⊢
  have z := (read (h k l)).1
  rw [normal a (fun m => g (by have := phase m;omega)),
    normal b (fun m => w (by have := phase m;omega))] at z
  rw [beat,beat,show (s%11+k)%11=(s+k)%11 by omega,show (t%11+k)%11=(t+k)%11 by omega]
  exact z

theorem identify (a : Armed x) (b : Armed y) {u v : Nat}
    (h : Same x y s t ↑u ↑v n) (hu : 15+u≤n) (hv : 15+v≤n) :
    u=v ∧ s%11=t%11 := by
  have e : u=v := by
    rcases Nat.lt_trichotomy u v with l|l|l
    · exact False.elim (apart a b s t v (by omega : (u:Int)<↑v) (fun i w => h i (by omega)))
    · exact l
    exact False.elim (apart b a t s u (by omega : (v:Int)<↑u)
      (fun i w => (h i (by omega)).symm))
  subst v
  have g : Same x y s t ↑u ↑u (11+u) := fun i w => h i (by omega)
  have m := g.west u
  rw [Int.sub_self] at m
  exact ⟨rfl,aligned a b m⟩

end Rule30.Quick.Stop.Free.Trace
