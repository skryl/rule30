import Rule30.PacketTargetGround

namespace Rule30.Diagonal.Packets.Ground

private theorem decode (x : Row) (i : Int) (h : Sync (right x 1) i) :
    x i=true ∧ x (i+1)=true := by
  have e (a b c d f g : Bool) :
      localRule a b c = false → localRule b c d = false →
      localRule c d f = true → localRule d f g = false → a=true ∧ b=true := by
    decide +revert
  have u (j : Int) : right x 1 j = localRule (x j) (x (j+1)) (x (j+2)) := by
    simpa [right,run] using step x 0 j
  rw [Sync,u,u,u,u,show i+1+1=i+2 by omega,
      show i+1+2=i+3 by omega,show i+2+1=i+3 by omega,
      show i+3+1=i+2+2 by omega] at h
  exact e _ _ _ _ _ _ h.1 h.2.1 h.2.2.1 h.2.2.2

def EqualTo (x y : Row) (n : Int) := ∀ i ≤ n, x i = y i

private theorem extend {x y : Row} {i n : Int} (h : EqualTo (right x 1) (right y 1) n)
    (lo : i ≤ n) (a : x i = y i) (b : x (i+1) = y (i+1)) :
    EqualTo x y i := by
  have e (j : Int) (le : j≤n) (c : x (j+1) = y (j+1)) (d : x (j+2) = y (j+2)) :
      x j = y j := by
    have t := h j le
    rw [step,step] at t
    simp only [right,run,Int.natCast_zero,Int.add_zero,c,d,localRule,Bool.xor_left_inj] at t
    exact t
  have s (k : Nat) : x (i-k) = y (i-k) ∧ x (i-k+1) = y (i-k+1) := by
    induction k with
    | zero => simp [a,b]
    | succ k ih =>
      rw [show i-↑(k+1:Nat)+1=i-k by omega]
      exact ⟨e _ (by omega) (by rw [show i-↑(k+1:Nat)+1=i-k by omega,ih.1])
        (by rw [show i-↑(k+1:Nat)+2=i-k+1 by omega,ih.2]),ih.1⟩
  intro j hj
  have r := (s (i-j).toNat).1
  rwa [show i-↑(i-j).toNat=j by omega] at r

theorem back {x : Row} {t : Nat} {n : Int}
    (h : EqualTo (right x 1) (right stock (t+1)) n) :
    EqualTo x (right stock t) (n-512) := by
  obtain ⟨i,lo,hi,a⟩ := sync (t+1) n
  have b : Sync (right x 1) i := by
    rw [Sync,h _ (by omega),h _ (by omega),h _ (by omega),h _ (by omega)]
    exact a
  rw [add] at a h
  have p := decode _ _ a
  have q := decode _ _ b
  have e := extend h (by omega : i≤n) (q.1.trans p.1.symm) (q.2.trans p.2.symm)
  exact fun j hj => e _ (by omega)

theorem past {x : Row} {t a : Nat} {n : Int}
    (h : EqualTo (right x t) (right stock (a+t)) n) :
    EqualTo x (right stock a) (n-512*t) := by
  induction t generalizing n with
  | zero =>
    intro i hi
    have v := h i (by omega)
    simpa [right,run] using v
  | succ t ih =>
    rw [add,← Nat.add_assoc] at h
    rw [show n-512*↑(t+1:Nat)=n-512-512*t by omega]
    exact ih (back h)

end Rule30.Diagonal.Packets.Ground
